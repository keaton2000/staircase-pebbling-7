import Cache
import Bridge
set_option autoImplicit false
namespace Strip
abbrev Tape := List Char
abbrev Check := Tape → Option Tape

def every {α : Type} (xs : List α) (f : α → Check) : Check :=
  match xs with
  | [] => some
  | x::ys => fun s => (f x s).bind (every ys f)

theorem every_mem {α : Type} {xs : List α} {f : α → Check} {s t : Tape}
    (h : every xs f s = some t) {x : α} (m : x ∈ xs) :
    ∃ u v, f x u = some v := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    change (f y s).bind (every ys f) = some t at h
    cases e : f y s with
    | none => rw [e] at h; contradiction
    | some v =>
      rw [e] at h
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,_,e⟩
      · exact ih (s:=v) h m

def getTabs (ph : Nat) := if ph=0 then tables 0 else if ph=1 then tables 1 else tables ph
theorem getTabs_eq (ph : Nat) : getTabs ph = tables ph := by
  unfold getTabs;split <;> simp_all

def misses (ph n i : Nat) (d : Bag) : Bool := Id.run do
  let some z := (getTabs ph)[n]? | return false
  let some p := z.2[i]? | return false
  return real ph p.1 && fastLost z.1 p.1 p.2 d

theorem misses_ok {ph n i : Nat} {d : Bag} (h : misses ph n i d) (s : Solves ph n true d) : False := by
  unfold misses at h
  rw [getTabs_eq] at h
  unfold tables at h
  simp only [List.getElem?_toArray,List.getElem?_map] at h
  cases e : (List.range 13)[n]? with
  | none => simp [e,Id.run] at h
  | some j =>
    have hj : j = n := by rw [List.getElem?_eq_some_iff] at e; obtain ⟨_,rfl⟩ := e;simp
    subst j
    cases a : (info ph n).2[i]? with
    | none => simp [e,a,Id.run] at h
    | some p =>
      simp [e,a,Id.run] at h
      have m := List.mem_of_getElem? a
      simp only [info,List.mem_map,List.mem_range] at m
      obtain ⟨k,hk,rfl⟩ := m
      have hh := h
      apply fast_ok _ hh.2 (s (4+k) (by omega) (by omega) hh.1)
      simp only
      split
      · assumption
      · simp [goodW,wt]

def failsAt (ph l r w i : Nat) (a : Rows) : Bool :=
  if a.length = w then misses ph w i (pack l a r)
  else match a with
    | [] => false
    | c::b => failsAt (flip7 ph) (l/2+c.length) r w i b

theorem failsAt_ok {ph l r w i : Nat} {a : Rows} (h : failsAt ph l r w i a)
    (p : Possible ph l a r) : False := by
  induction a generalizing ph l with
  | nil =>
    rw [failsAt] at h
    split at h
    · subst w;exact misses_ok h p.win
    · contradiction
  | cons c a ih =>
    rw [failsAt] at h
    split at h
    · subst w;exact misses_ok h p.win
    · exact ih h p.next

end Strip

import Weight
set_option autoImplicit false
namespace Strip
abbrev Cache := Std.HashSet Bag
def safe (ph n t : Nat) (m : Cache) := ∀ d ∈ m, ¬ Reach (edge ph n true) t d

def children (adj : Adj) (d : Bag) : Rows :=
  (distinct d).flatMap fun x =>
    let b := d.erase x
    if b.contains x then
      let rest := b.erase x
      (adj[x]?.getD []).map fun y => y::rest
    else []

theorem child {ph n t : Nat} {d : Bag} (h : Reach (edge ph n true) t d) (ht : t ∉ d) :
    ∃ b ∈ children (graph ph n) d, Reach (edge ph n true) t b ∧ b.length < d.length := by
  cases h with
  | here m => contradiction
  | @move _ x y a q e r =>
    have m := mem_distinct (q.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=x::a)))
    have q1 := q.erase x
    rw [List.erase_cons_head] at q1
    have m1 := q1.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=a))
    have q2 := q1.erase x
    rw [List.erase_cons_head] at q2
    refine ⟨y::(d.erase x).erase x,List.mem_flatMap.mpr ⟨x,m,?_⟩,r.perm (.cons y q2),?_⟩
    · simp only [List.contains_iff_mem,m1,if_true]
      exact List.mem_map.mpr ⟨y,adj_ok e,rfl⟩
    · rw [List.length_cons,q2.length_eq,q.length_eq];simp

def visit (f : Bag → Cache → Option Cache) : Rows → Cache → Option Cache
| [],m => some m
| b::bs,m => (f b m).bind (visit f bs)

theorem visit_ok {ph n t : Nat} {f : Bag → Cache → Option Cache} {a : Rows} {m m' : Cache}
    (h : visit f a m = some m') (s : safe ph n t m)
    (step : ∀ b ∈ a, ∀ u v, safe ph n t u → f b u = some v → safe ph n t v ∧ ¬ Reach (edge ph n true) t b) :
    safe ph n t m' ∧ ∀ b ∈ a, ¬ Reach (edge ph n true) t b := by
  induction a generalizing m with
  | nil => simp [visit] at h;subst m';simp [s]
  | cons b a ih =>
    rw [visit] at h
    cases e : f b m with
    | none => rw [e] at h;contradiction
    | some u =>
      rw [e] at h
      have p := step b (.head _) m u s e
      have q := ih h p.1 (fun x hx => step x (.tail _ hx))
      exact ⟨q.1,fun x hx => by rcases List.mem_cons.mp hx with rfl|g;exact p.2;exact q.2 x g⟩

def dead (adj : Adj) (t : Nat) (w : W) : Nat → Bag → Cache → Option Cache
| 0,_,_ => none
| k+1,d,m =>
  if cost w d < wt w t then some m
  else if d.contains t then none
  else if m.contains (d.mergeSort) then some m
  else (visit (dead adj t w k) (children adj d) m).map (·.insert d.mergeSort)

theorem dead_ok {ph n t k : Nat} {w : W} {d : Bag} {m m' : Cache} (hw : goodW ph n w)
    (s : safe ph n t m) (h : dead (graph ph n) t w k d m = some m') :
    safe ph n t m' ∧ ¬ Reach (edge ph n true) t d := by
  induction k generalizing d m m' with
  | zero => contradiction
  | succ k ih =>
    rw [dead] at h
    split at h
    · rename_i e;cases h; exact ⟨s,fun r => Nat.not_lt.mpr (bound hw r) e⟩
    split at h
    · contradiction
    rename_i ht
    split at h
    · rename_i e;cases h
      exact ⟨s,fun r => s _ (Std.HashSet.mem_iff_contains.mpr e) (r.perm (List.mergeSort_perm _ _))⟩
    simp at h;obtain ⟨u,hu,rfl⟩ := h
    have p := visit_ok hu s (fun _ _ _ _ => ih)
    have no : ¬ Reach (edge ph n true) t d := by
      intro r
      obtain ⟨b,hb,hr,_⟩ := child r (by simpa using ht)
      exact p.2 b hb hr
    refine ⟨?_,no⟩
    intro a ha r
    rcases Std.HashSet.mem_insert.mp ha with h|h
    · have e := eq_of_beq h
      subst a
      exact no (r.perm (List.mergeSort_perm _ _).symm)
    · exact p.1 _ h r

def fastLost (adj : Adj) (t : Nat) (w : W) (d : Bag) :=
  if d.length ≤ 7 then lost adj t w d.length d
  else (dead adj t w d.length d {}).isSome

theorem fast_ok {ph n t : Nat} {w : W} {d : Bag} (hw : goodW ph n w)
    (h : fastLost (graph ph n) t w d) (p : Reach (edge ph n true) t d) : False := by
  unfold fastLost at h
  split at h
  · exact lost_ok hw h (Nat.le_refl _) p
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  exact (dead_ok hw (by simp [safe]) hu).2 p
end Strip

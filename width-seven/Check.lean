import Lower
open Strip
set_option autoImplicit false

def gap (a : Rows) : Int := ((totals a).sum : Int) - a.length
def price (ph l : Nat) (a : Rows) := val ph (a.length%4) l (mass (totals a))

def prior (n : Nat) := ∀ ph l a, ph < 2 → a.length < n → Possible ph l a 0 →
    price ph l a ≤ gap a

theorem gap_step (c : Bag) (a : Rows) : gap (c::a) = gap a + c.length - 1 := by
  simp [gap,totals];omega

theorem pass7 {start init lo hi d ph l n : Nat} {a b : Rows} {s : Int} {u v : Tape}
    (prev : prior n) (small : b.length ≤ n)
    (low : lo ≤ a.length+b.length) (high : hi = 0 ∨ a.length+b.length ≤ hi)
    (p : Possible start init (a++b) 0) (q : Possible ph l b 0)
    (h : visit7 start init lo hi d a ph (b.length%4) l (mass (totals b)) s u = some v) :
    0 ≤ gap b + s := by
  induction d generalizing a b ph l s u v with
  | zero => contradiction
  | succ d ih =>
    rw [visit7] at h
    split at h
    · cases h
    rename_i terminal
    cases b with
    | nil => simp [gap,totals,mass] at terminal low ⊢;omega
    | cons c b =>
      simp only [List.length_cons] at high small low
      rw [if_neg (by omega)] at h
      let y := mass (totals b)
      let r := y/2+c.length
      have hc : c.length ∈ List.range (mass (totals (c::b))+1) := List.mem_range.mpr
        (show c.length < r+1 by unfold r;omega)
      obtain ⟨_,_,h1⟩ := every_mem h hc
      have hy : y ∈ [2*(r-c.length),2*(r-c.length)+1] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false];unfold r;omega
      obtain ⟨_,_,h2⟩ := every_mem h1 hy
      simp only [List.length_cons,show ((b.length+1)%4+3)%4=b.length%4 by omega] at h2
      rw [gap_step]
      split at h2
      · rename_i pos
        have hh := prev _ _ _ (by unfold flip7;omega) (by omega) q.next
        unfold price at hh
        unfold y at pos
        omega
      obtain ⟨t,t',h3⟩ := every_mem h2 (q.canon c (.head _))
      have p' : Possible start init ((a++[c])++b) 0 := by simpa using p
      cases t with
      | nil => contradiction
      | cons token rest =>
        simp only at h3
        split at h3
        · have e := ih (by omega) (by simp;omega) (by simp;omega) p' q.next h3
          omega
        · split at h3
          · rename_i e; exact False.elim (failsAt_ok e p'.cut)
          · cases h3


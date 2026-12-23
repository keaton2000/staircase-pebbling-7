import Tables
import Check
open Strip
set_option autoImplicit false

theorem initial_valid (n : Nat) : prior n := by
  induction n with
  | zero => intro _ _ _ _ h;omega
  | succ n ih =>
    intro ph l a hp hn p
    by_cases small : l < 8 ∧ mass (totals a) < 8
    · have h := coreCheck _ (List.mem_range.mpr hp) (a.length%4) (List.mem_range.mpr (by omega))
        _ (List.mem_range.mpr small.1) _ (List.mem_range.mpr small.2)
      unfold base7 run7 at h
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
      have e := pass7 (a:=[]) ih (by omega) (by simp) (.inl rfl) p p hv
      unfold price
      omega
    cases a with
    | nil =>
      simp [totals,mass] at small
      simp [price,val,gap,totals,mass,small]
    | cons c b =>
      simp only [List.length_cons] at hn
      have e := ih _ _ _ (by unfold flip7;omega) (by omega) p.next
      have f := large (ph:=ph) (m:=(b.length+1)%4) (l:=l) (y:=mass (totals b)) (c:=c.length)
        (by change ¬ (l < 8 ∧ mass (totals b)/2+c.length < 8) at small;omega)
      rw [show ((b.length+1)%4+3)%4=b.length%4 by omega] at f
      rw [gap_step]
      unfold price at *
      change val ph ((b.length+1)%4) l (mass (totals b)/2+c.length) ≤ _
      omega

def Checked (ph lo hi k : Nat) := ∃ data : Nat → String,
  ∀ r ∈ List.range 8, end7 ph lo hi k r (data r) = true

theorem fromChecked {ph lo hi k : Nat} {a : Rows}
    (cert : Checked ph lo hi k) (hp : ph < 2) (hk : k ≤ 3)
    (low : lo ≤ a.length) (high : hi = 0 ∨ a.length ≤ hi) (hm : lo%4 = a.length%4)
    (p : Possible ph 0 a 0) : (k : Int) ≤ gap a := by
  have prev := initial_valid (a.length+1)
  have b := prev ph 0 a hp (by omega) p
  unfold price at b
  by_cases hr : mass (totals a) < 8
  · obtain ⟨data,h⟩ := cert
    have e := h _ (List.mem_range.mpr hr)
    rw [end7,hm,Bool.or_eq_true] at e
    rcases e with e|e
    · exact Int.le_trans (of_decide_eq_true e) b
    unfold run7 at e
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp e
    have x := pass7 (a:=[]) prev (by omega) (by simpa using low) (by simpa using high) p p hv
    omega
  · simp [val,Nat.le_of_not_lt hr] at b;omega

def LowerBound (ph n k : Nat) := ∀ m, Attains ph n m → k ≤ m

theorem derive {ph lo hi k n : Nat} (cert : Checked ph lo hi k) (hp : ph < 2) (hk : k ≤ 3)
    (low : lo ≤ n) (high : hi = 0 ∨ n ≤ hi) (hm : lo%4 = n%4) : LowerBound ph n (n+k) := by
  rintro m ⟨d,hd,gd,sd⟩
  obtain ⟨a,len,ga,ca,pa⟩ := group_rows n 1 d (by intro v h;have := gd v h;omega)
  have q : Possible ph 0 a 0 := by
    refine ⟨ga,ca,?_⟩
    unfold Wins pack
    simp only [List.replicate_zero,List.nil_append,List.append_nil,len]
    intro t ht hu hr
    apply Reach.perm _ pa
    apply extend_reach (sd t ht hu hr)
    intro x y e
    simp [edge] at e ⊢
    exact ⟨⟨⟨Or.inl e.1.1.1, Or.inl e.1.1.2⟩,e.1.2⟩,e.2⟩
  have e := fromChecked cert hp hk (by omega) (by omega) (by omega) q
  rw [gap,len,←body_length a 1,pa.length_eq,hd] at e
  omega


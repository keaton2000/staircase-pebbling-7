import End0_1
import End1_1
import End0_3
import End1_3
import End0_4
import End1_4
import End0_9
import End1_9
import End0_10
import End1_10
import End0_11
import End0_15
import End0_17
import Basic
import Direct
import Upper
set_option autoImplicit false

theorem cert0_1 : Checked 0 1 1 2 := ⟨dataEnd0_1,okEnd0_1⟩
theorem cert1_1 : Checked 1 1 1 3 := ⟨dataEnd1_1,okEnd1_1⟩
theorem cert0_3 : Checked 0 3 3 3 := ⟨dataEnd0_3,okEnd0_3⟩
theorem cert1_3 : Checked 1 3 3 2 := ⟨dataEnd1_3,okEnd1_3⟩
theorem cert0_4 : Checked 0 4 0 2 := ⟨dataEnd0_4,okEnd0_4⟩
theorem cert1_4 : Checked 1 4 0 2 := ⟨dataEnd1_4,okEnd1_4⟩
theorem cert0_9 : Checked 0 9 0 2 := ⟨dataEnd0_9,okEnd0_9⟩
theorem cert1_9 : Checked 1 9 9 3 := ⟨dataEnd1_9,okEnd1_9⟩
theorem cert0_10 : Checked 0 10 0 2 := ⟨dataEnd0_10,okEnd0_10⟩
theorem cert1_10 : Checked 1 10 0 2 := ⟨dataEnd1_10,okEnd1_10⟩
theorem cert0_11 : Checked 0 11 0 2 := ⟨dataEnd0_11,okEnd0_11⟩
theorem cert0_15 : Checked 0 15 0 3 := ⟨dataEnd0_15,okEnd0_15⟩
theorem cert0_17 : Checked 0 17 0 3 := ⟨dataEnd0_17,okEnd0_17⟩
theorem cert0_5 : Checked 0 5 0 1 := ⟨fun _ => "",by native_decide⟩
theorem cert0_6 : Checked 0 6 0 1 := ⟨fun _ => "",by native_decide⟩
theorem cert0_7 : Checked 0 7 0 1 := ⟨fun _ => "",by native_decide⟩
theorem cert1_5 : Checked 1 5 0 2 := ⟨fun _ => "",by native_decide⟩
theorem cert1_6 : Checked 1 6 0 1 := ⟨fun _ => "",by native_decide⟩
theorem cert1_7 : Checked 1 7 0 1 := ⟨fun _ => "",by native_decide⟩

theorem longLower {p n : Nat} (hp : p < 2) (hn : 15 ≤ n) : LowerBound p n (cost7 p n) := by
  simp only [cost7,if_neg (show ¬ n < 15 by omega)]
  rcases show p=0 ∨ p=1 by omega with rfl|rfl
  · rcases show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with h|h|h|h
    · simp [show n%2=0 by omega,h]
      exact derive cert0_4 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=1 by omega,h]
      exact derive cert0_17 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=0 by omega,h]
      exact derive cert0_10 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=1 by omega,h]
      exact derive cert0_15 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
  · rcases show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with h|h|h|h
    · simp [show n%2=0 by omega,h]
      exact derive cert1_4 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=1 by omega,h]
      exact derive cert1_5 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=0 by omega,h]
      exact derive cert1_10 (by decide) (by decide) (by omega) (.inl rfl) (by omega)
    · simp [show n%2=1 by omega,h]
      exact derive cert1_7 (by decide) (by decide) (by omega) (.inl rfl) (by omega)

theorem short0 (n : Nat) (h : n < 15) : Optimal 0 n (cost7 0 n) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨empty7 0,fun _ _ => Nat.zero_le _⟩
  · exact ⟨u0_1,derive (n:=1) cert0_1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Tiny.tiny u0_2 (by native_decide)
  · exact ⟨u0_3,derive (n:=3) cert0_3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_4,derive (n:=4) cert0_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_5,derive (n:=5) cert0_5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_6,derive (n:=6) cert0_6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_7,derive (n:=7) cert0_7 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_8,derive (n:=8) cert0_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_9,derive (n:=9) cert0_9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_10,derive (n:=10) cert0_10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_11,derive (n:=11) cert0_11 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨join7 rfl u0_5 (prime7 0),derive (n:=12) cert0_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u0_13,derive (n:=13) cert0_9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨join7 rfl u0_7 (prime7 0),derive (n:=14) cert0_10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem short1 (n : Nat) (h : n < 15) : Optimal 1 n (cost7 1 n) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨empty7 1,fun _ _ => Nat.zero_le _⟩
  · exact ⟨u1_1,derive (n:=1) cert1_1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Tiny.tiny u1_2 (by native_decide)
  · exact ⟨u1_3,derive (n:=3) cert1_3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_4,derive (n:=4) cert1_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_5,derive (n:=5) cert1_5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_6,derive (n:=6) cert1_6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime7 0,derive (n:=7) cert1_7 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_8,derive (n:=8) cert1_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_9,derive (n:=9) cert1_9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨u1_10,derive (n:=10) cert1_10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime7 1,derive (n:=11) cert1_7 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨join7 rfl (prime7 0) u0_5,derive (n:=12) cert1_4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨join7 rfl u1_6 (prime7 0),derive (n:=13) cert1_5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨join7 rfl (prime7 0) u0_7,derive (n:=14) cert1_10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem exact7 (p n : Nat) (hp : p < 2) : Optimal p n (cost7 p n) := by
  by_cases h : 15 ≤ n
  · exact ⟨upperLong hp h,longLower hp h⟩
  rcases show p=0 ∨ p=1 by omega with rfl|rfl
  · exact short0 n (by omega)
  · exact short1 n (by omega)
#print axioms exact7

import Pieces
set_option autoImplicit false

/-- The unprimed graph starts with three vertices, the primed graph with four. -/
def cost7 (p n : Nat) : Nat :=
  if n < 15 then
    if p = 0 then [0,3,5,6,6,6,7,8,10,11,12,13,14,15,16][n]?.getD 0
    else [0,4,5,5,6,7,7,8,10,12,12,12,14,15,16][n]?.getD 0
  else if n%2 = 0 then n+2
  else if p = 0 then n+3
  else if n%4 = 3 then n+1 else n+2

def stack7 : Bag := [5,5,5,5]

theorem repeat7 (t : Nat) : ∃ b : Bag, b.length = 2+4*t ∧
    Works 0 (4+4*t) (stack7++b) := by
  induction t with
  | zero => exact ⟨[12,14],rfl,cap7⟩
  | succ t ih =>
    obtain ⟨b,hb,g⟩ := ih
    refine ⟨shift 4 (stack7++b),?_,?_⟩
    · rw [shift,List.length_map,List.length_append,hb,show stack7.length=4 by rfl];omega
    · rw [show 4+4*(t+1)=4+(4+4*t) by omega]
      exact glue (h:=1) (p:=0) (k:=4) (a:=stack7) (c:=stack7) (b:=b) rfl (by omega) mid7 g

theorem prime7 (t : Nat) : Attains 1 (7+4*t) (8+4*t) := by
  obtain ⟨b,hb,g⟩ := repeat7 t
  have e := glue (h:=1) (p:=1) (k:=3) (a:=[8,10]) (c:=stack7) (b:=b) rfl (by omega) head7 g
  rw [show 7+4*t=3+(4+4*t) by omega]
  refine ⟨_,?_,e⟩
  simp [shift,stack7,hb];omega

theorem fit {p n k m j : Nat} (h : Attains p m j) (a : n=m) (b : k=j) : Attains p n k := by
  rwa [a,b]

theorem empty7 (p : Nat) : Attains p 0 0 := ⟨[],rfl,by simp,fun t l u => by omega⟩

theorem upperLong {p n : Nat} (hp : p < 2) (hn : 15 ≤ n) : Attains p n (cost7 p n) := by
  simp only [cost7,if_neg (show ¬ n < 15 by omega)]
  rcases show p=0 ∨ p=1 by omega with rfl|rfl
  · rcases show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with h|h|h|h
    · exact fit (join7 (by decide) u0_5 (prime7 ((n-12)/4))) (by omega) (by split <;> omega)
    · exact fit (join7 (by decide) u0_5 (join7 (by omega) (prime7 ((n-17)/4)) u0_5))
        (by omega) (by repeat first | omega | split)
    · exact fit (join7 (by decide) u0_7 (prime7 ((n-14)/4))) (by omega) (by split <;> omega)
    · by_cases h15 : n=15
      · subst n; exact join7 (by decide) u0_5 u1_10
      exact fit (join7 (by decide) u0_7 (join7 (by omega) (prime7 ((n-19)/4)) u0_5))
        (by omega) (by repeat first | omega | split)
  · rcases show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with h|h|h|h
    · exact fit (join7 (by omega) (prime7 ((n-12)/4)) u0_5) (by omega) (by split <;> omega)
    · exact fit (join7 (by decide) u1_6 (prime7 ((n-13)/4))) (by omega) (by repeat first | omega | split)
    · exact fit (join7 (by omega) (prime7 ((n-14)/4)) u0_7) (by omega) (by split <;> omega)
    · exact fit (prime7 ((n-7)/4)) (by omega) (by repeat first | omega | split)


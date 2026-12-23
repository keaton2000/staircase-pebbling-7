import Final
import Grid
namespace Grid
set_option autoImplicit false
abbrev Point := Int × Int
def member7 (p n : Nat) (x : Point) := inside p n x.1 x.2
def encode7 (p : Nat) (x : Point) := label p x.1 x.2
def legal7 (p n : Nat) (x : Nat) := 4 ≤ x ∧ x < 4*(n+1) ∧ real p x

/-- The ordinary game on lattice points. The two copies at x are consumed. -/
inductive Can (p n : Nat) (t : Point) : List Point → Prop where
| here {d} : t ∈ d → Can p n t d
| move {d x y b} : d.Perm (x::x::b) → member7 p n x → member7 p n y →
    adjacent x.1 x.2 y.1 y.2 → Can p n t (y::b) → Can p n t d

def feasible (p n k : Nat) := ∃ d : List Point, d.length = k ∧
  (∀ x ∈ d, member7 p n x) ∧ ∀ t, member7 p n t → Can p n t d

def minimum7 (p n k : Nat) := feasible p n k ∧ ∀ m, feasible p n m → k ≤ m

theorem pointExists {p n x : Nat} (h : legal7 p n x) :
    ∃ z : Point, member7 p n z ∧ encode7 p z = x := by
  obtain ⟨i,j,a,b⟩ := onto (p:=p) (n:=n) h.1 h.2.1 h.2.2
  exact ⟨(i,j),a,b⟩

noncomputable def decode7 (p n x : Nat) : Point := by
  classical
  exact if h : legal7 p n x then Classical.choose (pointExists h) else (0,0)

theorem decOK {p n x : Nat} (h : legal7 p n x) :
    member7 p n (decode7 p n x) ∧ encode7 p (decode7 p n x) = x := by
  unfold decode7
  rw [dif_pos h]
  exact Classical.choose_spec (pointExists h)

theorem inv7 {p n : Nat} {x : Point} (h : member7 p n x) :
    decode7 p n (encode7 p x) = x := by
  have e := decOK (p:=p) (n:=n) (x:=encode7 p x) (bounds h)
  exact Prod.ext (one_to_one e.1 h e.2).1 (one_to_one e.1 h e.2).2

theorem forward {p n : Nat} {z : Point} {d : List Point} (h : Can p n z d) :
    Reach (edge p n false) (encode7 p z) (d.map (encode7 p)) := by
  induction h with
  | here m => exact .here (List.mem_map.mpr ⟨_,m,rfl⟩)
  | move q x y e _ ih => exact .move (q.map _) ((edges x y).mpr e) ih

theorem backward {p n t : Nat} {d : Bag} (h : Reach (edge p n false) t d) :
    Can p n (decode7 p n t) (d.map (decode7 p n)) := by
  induction h with
  | here m => exact .here (List.mem_map.mpr ⟨_,m,rfl⟩)
  | @move d x y b q e _ ih =>
    have hx : legal7 p n x := by
      simp [edge] at e
      exact ⟨e.1.1.1.1.1,e.1.1.1.1.2,e.1.1.1.2⟩
    have hy : legal7 p n y := by
      simp [edge] at e
      exact ⟨e.1.1.2.1.1,e.1.1.2.1.2,e.1.1.2.2⟩
    have a := decOK hx
    have c := decOK hy
    refine .move (q.map _) a.1 c.1 ((edges a.1 c.1).mp ?_) ih
    change edge p n false (encode7 p _) (encode7 p _) = true
    rwa [a.2,c.2]

theorem equivalence (p n k : Nat) : feasible p n k ↔ Attains p n k := by
  constructor
  · rintro ⟨d,l,g,s⟩
    refine ⟨d.map (encode7 p),by simpa,?_,?_⟩
    · intro x m
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact bounds (g z hz)
    intro t a b c
    obtain ⟨z,hz,rfl⟩ := pointExists (p:=p) (n:=n) (x:=t) ⟨a,b,c⟩
    exact forward (s z hz)
  · rintro ⟨d,l,g,s⟩
    refine ⟨d.map (decode7 p n),by simpa,?_,?_⟩
    · intro x m
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact (decOK (p:=p) (n:=n) (x:=z) (g z hz)).1
    intro t ht
    have a := bounds ht
    have e := backward (s (encode7 p t) a.1 a.2.1 a.2.2)
    rwa [inv7 ht] at e

theorem allLengths (p n : Nat) (hp : p < 2) : minimum7 p n (cost7 p n) := by
  have h := exact7 p n hp
  exact ⟨(equivalence _ _ _).mpr h.1,fun m hm => h.2 m ((equivalence _ _ _).mp hm)⟩

theorem unprimed (n : Nat) : minimum7 0 n (cost7 0 n) := allLengths 0 n (by decide)
theorem primed (n : Nat) : minimum7 1 n (cost7 1 n) := allLengths 1 n (by decide)
theorem exceptions : minimum7 0 11 13 ∧ minimum7 0 13 15 := ⟨unprimed 11,unprimed 13⟩
#print axioms allLengths
#print axioms unprimed
#print axioms primed
end Grid

namespace Grid

/-- The range of Conjecture 2.15 in arXiv:1611.09686. -/
theorem unprimedFormula (n : Nat) (h : 10 ≤ n) :
    minimum7 0 n (if n%2 = 0 ∨ n = 11 ∨ n = 13 then n+2 else n+3) := by
  have e := unprimed n
  by_cases a : n < 15
  · rcases show n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 by omega with rfl|rfl|rfl|rfl|rfl <;> exact e
  simp only [cost7,if_neg a] at e
  simpa [show n ≠ 11 by omega, show n ≠ 13 by omega] using e

theorem primedFormula (n : Nat) (h : 10 ≤ n) :
    minimum7 1 n (if n%4 = 3 then n+1 else n+2) := by
  have e := primed n
  by_cases a : n < 15
  · rcases show n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 by omega with rfl|rfl|rfl|rfl|rfl <;> exact e
  by_cases b : n%2 = 0
  · simpa [cost7,a,b,show n%4 ≠ 3 by omega] using e
  simpa [cost7,a,b] using e

theorem unique7 {p n a b : Nat} (x : minimum7 p n a) (y : minimum7 p n b) : a=b :=
  Nat.le_antisymm (x.2 _ y.1) (y.2 _ x.1)

/-- Exactly two exceptions to the proposed unprimed formula. -/
theorem classification (n : Nat) (h : 10 ≤ n) :
    minimum7 0 n (if n%2 = 0 then n+2 else n+3) ↔ n ≠ 11 ∧ n ≠ 13 := by
  have e := unprimedFormula n h
  constructor
  · intro q
    have u := unique7 e q
    split at u <;> split at u <;> omega
  · rintro ⟨a,b⟩
    simpa [a,b] using e

#print axioms unprimedFormula
#print axioms primedFormula
#print axioms classification
end Grid

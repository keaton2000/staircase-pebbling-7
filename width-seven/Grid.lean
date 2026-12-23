import Pebble
namespace Grid
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- For p=0 use diagonals 0 through n-1. For p=1 use 1 through n. -/
def inside (p n : Nat) (i j : Int) : Prop :=
  1 ≤ i+j ∧ i+j ≤ 7 ∧ (p : Int) ≤ i-j ∧ i-j < (p : Int)+n

def label (p : Nat) (i j : Int) : Nat :=
  (4*(i-j+1-p) + (if (i-j)%2 = 1 then (7-(i+j))/2 else (i+j-2)/2)).toNat

def adjacent (i j k l : Int) := (i = k ∧ (j+1 = l ∨ l+1 = j)) ∨
  (j = l ∧ (i+1 = k ∨ k+1 = i))

theorem bounds {p n : Nat} {i j : Int} (h : inside p n i j) :
    4 ≤ label p i j ∧ label p i j < 4*(n+1) ∧ real p (label p i j) := by
  unfold inside at h
  simp [real,label]
  split <;> omega

theorem onto {p n x : Nat} (a : 4 ≤ x) (b : x < 4*(n+1)) (u : real p x) :
    ∃ i j, inside p n i j ∧ label p i j = x := by
  let c : Int := ↑(x/4) - 1 + p
  let r : Int := ↑(x%4)
  simp [real] at u
  have ha : 1 ≤ x/4 := by omega
  have hb : x/4 ≤ n := by omega
  have hr : r ≤ 3 := by omega
  have hx : (x : Int) = 4*(c+1-p)+r := by dsimp [c,r];omega
  have hc : (p : Int) ≤ c ∧ c < (p : Int)+n := by omega
  have hu : r < 3 ∨ c%2=1 := by omega
  by_cases h : c%2 = 1
  · refine ⟨(c+7-2*r)/2,(7-2*r-c)/2,?_⟩
    have h1 : (c+7-2*r)/2 - (7-2*r-c)/2 = c := by omega
    have h2 : (c+7-2*r)/2 + (7-2*r-c)/2 = 7-2*r := by omega
    unfold inside label
    rw [h1,h2]
    split <;> omega
  · refine ⟨(c+2+2*r)/2,(2+2*r-c)/2,?_⟩
    have h1 : (c+2+2*r)/2 - (2+2*r-c)/2 = c := by omega
    have h2 : (c+2+2*r)/2 + (2+2*r-c)/2 = 2+2*r := by omega
    unfold inside label
    rw [h1,h2]
    split <;> omega

theorem one_to_one {p n : Nat} {i j k l : Int}
    (h : inside p n i j) (g : inside p n k l) (e : label p i j = label p k l) :
    i = k ∧ j = l := by
  unfold inside at *
  unfold label at e
  split at e <;> split at e <;> omega

theorem edges {p n : Nat} {i j k l : Int} (h : inside p n i j) (g : inside p n k l) :
    edge p n false (label p i j) (label p k l) = true ↔ adjacent i j k l := by
  have a := bounds h
  have b := bounds g
  simp [edge,adjacent,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  unfold inside at h g
  unfold label at *
  split <;> split <;> omega
end Grid


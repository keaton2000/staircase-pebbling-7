import Std
set_option autoImplicit false
abbrev Bag := List Nat
abbrev Graph := Nat → Nat → Bool
def real (ph x : Nat) : Bool := x%4 < 3 || (ph+x/4)%2 == 0
def flip7 (ph : Nat) := (ph+1)%2
def edge (ph n : Nat) (ext : Bool) (x y : Nat) : Bool :=
  let a := x/4
  let b := y/4
  let s := x%4+y%4
  let out := fun v => v == 0 || v == 4*(n+1)
  let valid := fun v => (4 <= v && v < 4*(n+1) && real ph v) || (ext && out v)
  valid x && valid y && (a+1 == b || b+1 == a) &&
    (out x || out y || s == 2 || s == 3)

inductive Reach (g : Graph) (t : Nat) : Bag → Prop where
| here {d} : t ∈ d → Reach g t d
| move {d x y b} : d.Perm (x::x::b) → g x y → Reach g t (y::b) → Reach g t d

def Solves (ph n : Nat) (ext : Bool) (d : Bag) :=
  ∀ t, 4 ≤ t → t < 4*(n+1) → real ph t → Reach (edge ph n ext) t d

def Attains (ph n k : Nat) := ∃ d : Bag, d.length = k ∧
  (∀ v ∈ d, 4 ≤ v ∧ v < 4*(n+1) ∧ real ph v) ∧ Solves ph n false d

def Optimal (ph n k : Nat) := Attains ph n k ∧ ∀ m, Attains ph n m → k ≤ m

theorem Reach.perm {g : Graph} {t : Nat} {a b : Bag} (h : Reach g t a)
    (p : b.Perm a) : Reach g t b := by
  cases h with
  | here m => exact .here (p.mem_iff.mpr m)
  | move q e r => exact .move (p.trans q) e r

def route (g : Graph) (t : Nat) (d : Bag) : List (Nat × Nat) → Bool
| [] => d.contains t
| (x,y)::r => d.contains x && (d.erase x).contains x && g x y &&
    route g t (y::(d.erase x).erase x) r

theorem route_ok {g : Graph} {t : Nat} {d : Bag} {r : List (Nat × Nat)}
    (h : route g t d r) : Reach g t d := by
  induction r generalizing d with
  | nil => exact .here (by simpa [route] using h)
  | cons p r ih =>
    rcases p with ⟨x,y⟩
    simp [route] at h
    exact .move ((List.perm_cons_erase h.1.1.1).trans
      (.cons x (List.perm_cons_erase h.1.1.2))) h.1.2 (ih h.2)

def upper (ph n k : Nat) (d : Bag) (rs : List (List (Nat × Nat))) :=
  d.length == k && d.all (fun v => 4 ≤ v && v < 4*(n+1) && real ph v) &&
  (List.range (4*n)).all fun i => !real ph (4+i) || route (edge ph n false) (4+i) d (rs[i]?.getD [])

theorem upper_ok {ph n k : Nat} {d : Bag} {rs : List (List (Nat × Nat))}
    (h : upper ph n k d rs) : Attains ph n k := by
  simp [upper,and_assoc] at h
  refine ⟨d,h.1,h.2.1,fun t l u ht => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact route_ok (by simpa [ht] using h.2.2 i (by omega))

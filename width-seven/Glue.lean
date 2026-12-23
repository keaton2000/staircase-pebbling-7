import Fold
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Valid (p n : Nat) (a : Bag) := ∀ x ∈ a, 4 ≤ x ∧ x < 4*(n+1) ∧ real p x
def Works (p n : Nat) (a : Bag) := Valid p n a ∧ Solves p n false a

theorem works_ok {p n : Nat} {a : Bag} {rs : List (List (Nat × Nat))}
    (h : upper p n a.length a rs) : Works p n a := by
  simp [upper,and_assoc] at h
  refine ⟨h.1,fun t l u ht => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact route_ok (by simpa [ht] using h.2 i (by omega))

def shift (k : Nat) (d : Bag) := d.map (4*k+·)

theorem translate {p q n t : Nat} {d : Bag} (k : Nat) (he : (p+k)%2=q)
    (h : Reach (edge q n false) t d) :
    Reach (edge p (k+n) false) (4*k+t) (shift k d) := by
  induction h with
  | here m => exact .here (List.mem_map.mpr ⟨_,m,rfl⟩)
  | @move _ x y b a e _ ih =>
    have ed : edge p (k+n) false (4*k+x) (4*k+y) := by
      simp [edge,real] at e ⊢; omega
    exact .move (a.map (4*k+·)) ed ih

theorem widen {p m n t : Nat} {d : Bag} (le : m ≤ n) (h : Reach (edge p m false) t d) :
    Reach (edge p n false) t d := by
  induction h with
  | here a => exact .here a
  | move a e _ ih =>
    refine .move a ?_ ih
    simp [edge,real] at e ⊢; omega

theorem glue {p q k h n : Nat} {a b c : Bag} (he : (p+k)%2 = q) (hn : h ≤ n)
    (l : Works p (k+h) (a ++ shift k c)) (r : Works q n (c ++ b)) :
    Works p (k+n) (a ++ shift k (c ++ b)) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · have := l.1 x (List.mem_append_left _ m)
      exact ⟨this.1,by omega,this.2.2⟩
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have e := r.1 y my
    simp [real] at e ⊢;omega
  intro t lo hi ht
  by_cases e : t < 4*(k+h+1)
  · unfold shift
    rw [List.map_append,←List.append_assoc]
    exact (widen (show k+h ≤ k+n by omega) (l.2 t lo e ht)).extra _
  · have z := translate k he (r.2 (t-4*k) (by omega) (by omega) (by simp [real] at ht ⊢;omega))
    rw [show 4*k+(t-4*k)=t by omega] at z
    exact (z.extra a).perm List.perm_append_comm

theorem join7 {p q k n i j : Nat} (he : (p+k)%2 = q)
    (u : Attains p k i) (v : Attains q n j) : Attains p (k+n) (i+j) := by
  obtain ⟨a,rfl,ga,sa⟩ := u
  obtain ⟨b,rfl,gb,sb⟩ := v
  have e := glue (h:=0) (a:=a) (c:=[]) (b:=b) he (Nat.zero_le n)
    (by simp [shift];exact ⟨ga,sa⟩) ⟨gb,sb⟩
  exact ⟨_,by simp [shift],e⟩


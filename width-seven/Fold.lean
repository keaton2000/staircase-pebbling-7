import Pebble
set_option autoImplicit false
theorem Reach.extra {g : Graph} {t : Nat} {a : Bag} (h : Reach g t a)
    (b : Bag) : Reach g t (a ++ b) := by
  induction h with
  | here m => exact .here (List.mem_append_left _ m)
  | move q e _ ih => exact .move (q.append_right _) e ih

theorem Reach.add {g : Graph} {t : Nat} {a : Bag} (h : Reach g t a)
    (v : Nat) : Reach g t (v::a) :=
  (h.extra [v]).perm (List.perm_append_comm (l₁ := a) (l₂ := [v])).symm

def foldBag (z : Nat) (f : Nat → Nat) (a : Bag) : Bag :=
  ((a.filter (· != z)).map f) ++ List.replicate (a.count z / 2) (f z)

theorem fold_perm {z : Nat} {f : Nat → Nat} {a b : Bag} (p : a.Perm b) :
    (foldBag z f a).Perm (foldBag z f b) := by
  unfold foldBag
  rw [p.count_eq]
  exact ((p.filter _).map _).append_right _

theorem fold_cons {z x : Nat} {f : Nat → Nat} {a : Bag} (h : x ≠ z) :
    foldBag z f (x::a) = f x :: foldBag z f a := by
  simp [foldBag,List.count_cons,h]

theorem fold_rep (z : Nat) (f : Nat → Nat) (a : Bag) (k : Nat) :
    (foldBag z f (List.replicate k z ++ a)).Perm
      (List.replicate ((a.count z+k)/2) (f z) ++ ((a.filter (· != z)).map f)) := by
  unfold foldBag
  have h : (List.replicate k z).filter (· != z) = [] := by
    induction k <;> simp_all [List.replicate_succ]
  simp only [List.filter_append,h,List.nil_append,List.count_append,List.count_replicate,
    beq_self_eq_true,if_true,Nat.add_comm k]
  exact List.perm_append_comm

theorem fold_reach {g g' : Graph} {z t : Nat} {f : Nat → Nat} {d : Bag}
    (he : ∀ x y, g x y → (f x = f y ∨ (x ≠ z ∧ y ≠ z ∧ g' (f x) (f y))))
    (ht : t ≠ z) (h : Reach g t d) : Reach g' (f t) (foldBag z f d) := by
  induction h with
  | here m =>
    apply Reach.here
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,by simp [ht]⟩,rfl⟩)
  | @move d x y b p e _ ih =>
    apply Reach.perm _ (fold_perm p)
    rcases he x y e with eq | ⟨hx,hy,ee⟩
    · by_cases hx : x = z
      · subst x
        have pp := fold_rep z f b 2
        rw [Nat.add_div_right _ (by decide : 0 < 2),List.replicate_succ,List.cons_append] at pp
        have pp' : (foldBag z f (z::z::b)).Perm (f z::foldBag z f b) :=
          pp.trans (.cons _ List.perm_append_comm)
        apply Reach.perm _ pp'
        by_cases hy : y = z
        · subst y
          have aux := fold_rep z f b 1
          have hd : (b.count z+1)/2 = b.count z/2 ∨ (b.count z+1)/2 = b.count z/2+1 := by omega
          rcases hd with hd|hd <;> rw [hd] at aux
          · exact (ih.perm (aux.trans List.perm_append_comm).symm).add _
          · rw [List.replicate_succ,List.cons_append] at aux
            exact ih.perm (aux.trans (.cons _ List.perm_append_comm)).symm
        · rwa [fold_cons hy,←eq] at ih
      · rw [fold_cons hx,fold_cons hx]
        by_cases hy : y = z
        · subst y
          have aux := fold_rep z f b 1
          have hd : (b.count z+1)/2 = b.count z/2 ∨ (b.count z+1)/2 = b.count z/2+1 := by omega
          rw [eq]
          rcases hd with hd|hd <;> rw [hd] at aux
          · exact ((ih.perm (aux.trans List.perm_append_comm).symm).add _).add _
          · rw [List.replicate_succ,List.cons_append] at aux
            exact (ih.perm (aux.trans (.cons _ List.perm_append_comm)).symm).add _
        · rw [fold_cons hy,←eq] at ih
          exact ih.add _
    · rw [fold_cons hx,fold_cons hx]
      rw [fold_cons hy] at ih
      exact .move (.refl _) ee ih

def leftF (x : Nat) := if x < 8 then 0 else x-4
def rightF (n x : Nat) := min x (4*(n+1))

set_option maxHeartbeats 4000000 in
theorem leftEdge (ph n x y : Nat) (h : edge ph (n+1) true x y) :
    leftF x = leftF y ∨ (x ≠ 0 ∧ y ≠ 0 ∧ edge (flip7 ph) n true (leftF x) (leftF y)) := by
  simp [edge,real,flip7,leftF] at *
  split <;> split <;> omega

set_option maxHeartbeats 4000000 in
theorem rightEdge (ph n x y : Nat) (h : edge ph (n+1) true x y) :
    rightF n x = rightF n y ∨ (x ≠ 4*(n+2) ∧ y ≠ 4*(n+2) ∧
      edge ph n true (rightF n x) (rightF n y)) := by
  simp [edge,real,flip7,rightF] at *
  omega

abbrev Rows := List Bag
def Good (cs : Rows) := ∀ c ∈ cs, ∀ x ∈ c, x < 4
def body (j : Nat) : Rows → Bag
| [] => []
| c::cs => c.map (4*j+·) ++ body (j+1) cs
def pack (l : Nat) (cs : Rows) (r : Nat) :=
  List.replicate l 0 ++ (body 1 cs ++ List.replicate r (4*(cs.length+1)))
def Wins (ph l : Nat) (cs : Rows) (r : Nat) := Solves ph cs.length true (pack l cs r)

theorem body_app (j : Nat) (a b : Rows) :
    body j (a++b) = body j a ++ body (j+a.length) b := by
  induction a generalizing j with
  | nil => simp [body]
  | cons c a ih =>
    simp [body,ih,show j+1+a.length=j+(a.length+1) by omega]

theorem body_rng {j v : Nat} {cs : Rows} (g : Good cs) (m : v ∈ body j cs) :
    4*j ≤ v ∧ v < 4*(j+cs.length) := by
  induction cs generalizing j with
  | nil => simp [body] at m
  | cons c cs ih =>
    simp [body] at m
    simp [Good] at g
    simp only [List.length_cons]
    rcases m with ⟨x,h,rfl⟩|h
    · have := g.1 x h; omega
    · have := ih g.2 h; omega

theorem left_body (j : Nat) (cs : Rows) (hj : 0 < j) :
    (body (j+1) cs).map leftF = body j cs := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    simp only [body,List.map_append,ih (j+1) (by omega),List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [leftF]; split <;> omega

theorem shrink {z k : Nat} {a : Bag} (f : Nat → Nat) (h : z ∉ a) :
    (foldBag z f (List.replicate k z ++ a)).Perm
      (List.replicate (k/2) (f z) ++ a.map f) := by
  have p := fold_rep z f a k
  have hf : a.filter (· != z) = a := List.filter_eq_self.mpr (by
    intro x hx; simp; intro e; exact h (e ▸ hx))
  simpa [hf,List.count_eq_zero.mpr h] using p

theorem rep_add (a b v : Nat) : List.replicate (a+b) v =
    List.replicate a v ++ List.replicate b v := by
  induction a <;> simp_all [Nat.succ_add,List.replicate_succ]

theorem const_map {c : Bag} {f : Nat → Nat} {x : Nat} (h : ∀ i ∈ c, f i = x) :
    c.map f = List.replicate c.length x := by
  induction c with
  | nil => rfl
  | cons i c ih => simp_all [List.replicate_succ]

theorem peelL {c : Bag} {cs : Rows} {ph l r : Nat} (g : Good (c::cs))
    (h : Wins ph l (c::cs) r) : Wins (flip7 ph) (l/2+c.length) cs r := by
  intro t ht hu hr
  have ht' := h (t+4) (by omega) (by simp;omega) (by simp [real,flip7] at *;omega)
  have a := fold_reach (leftEdge ph cs.length) (by omega) ht'
  rw [show leftF (t+4)=t by simp [leftF];omega] at a
  apply a.perm
  unfold pack
  apply List.Perm.symm
  refine (shrink leftF ?_).trans ?_
  · simp only [List.mem_append,List.mem_replicate]
    have hh := @body_rng 1 0 _ g
    rintro (m|m); exact absurd (hh m).1 (by decide); omega
  · have hh : (c.map (4*1+·)).map leftF = List.replicate c.length 0 := by
      rw [List.map_map]
      apply const_map
      intro i hi
      have := g c (by simp) i hi
      simp [leftF];omega
    simp only [List.map_append,body,hh,left_body 1 cs (by decide),List.map_replicate,
      List.length_cons,rep_add,List.append_assoc]
    rw [show leftF 0=0 by rfl,show leftF (4*(cs.length+1+1))=4*(cs.length+1) by
      simp [leftF];split <;> omega]

theorem peelR {c : Bag} {cs : Rows} {ph l r : Nat} (g : Good (cs++[c]))
    (h : Wins ph l (cs++[c]) r) : Wins ph l cs (r/2+c.length) := by
  intro t ht hu hr
  have ht' := h t ht (by simp;omega) hr
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at ht'
  have a := fold_reach (rightEdge ph cs.length) (by omega) ht'
  rw [show rightF cs.length t=t by simp [rightF];omega] at a
  apply a.perm
  unfold pack
  apply List.Perm.symm
  rw [← List.append_assoc,List.length_append,List.length_singleton]
  refine (fold_perm List.perm_append_comm).trans ((shrink _ ?_).trans ?_)
  · simp only [List.mem_append,List.mem_replicate]
    rintro (m|m)
    · omega
    · have hh := body_rng g m
      simp at hh;omega
  · let n := cs.length
    have hh : (body 1 cs).map (rightF cs.length) = body 1 cs := by
      refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
      intro i hi
      have := body_rng (cs:=cs) (fun d hd => g d (by simp [hd])) hi
      simp [rightF];omega
    have hm : (c.map (4*(1+cs.length)+·)).map (rightF cs.length) =
        List.replicate c.length (4*(cs.length+1)) := by
      rw [List.map_map]
      apply const_map
      intro i _
      simp [rightF];omega
    rw [body_app]
    simp only [body,List.append_nil,List.map_append,hh,hm,List.map_replicate,
      show rightF cs.length (4*(cs.length+2))=4*(cs.length+1) by simp [rightF];omega,
      show rightF cs.length 0=0 by simp [rightF],rep_add]
    exact List.perm_append_comm.trans (by simp [List.append_assoc,Nat.add_comm c.length])

import Bridge

set_option autoImplicit false
theorem sumapp (a b : Bag) : (a++b).sum = a.sum+b.sum := by
  induction a <;> simp_all [Nat.add_assoc]

theorem sorted_col {a : Bag} (g : ∀ x ∈ a, x < 4) (b : Nat)
    (hb : ∀ x ∈ a, b ≤ x) (hs : a.Pairwise (· ≤ ·)) : a ∈ cols a.length b := by
  induction a generalizing b with
  | nil => simp [cols]
  | cons i a ih =>
    rw [List.length_cons,cols,List.mem_flatMap]
    refine ⟨i,List.mem_range.mpr (g i (.head _)),?_⟩
    rw [if_pos (hb i (.head _))]
    rw [List.pairwise_cons] at hs
    exact List.mem_map.mpr ⟨a,ih (fun x m => g x (.tail _ m)) i hs.1 hs.2,rfl⟩

theorem group_rows (n j : Nat) (d : Bag) (g : ∀ x ∈ d, 4*j ≤ x ∧ x < 4*(j+n)) :
    ∃ a : Rows, a.length = n ∧ Good a ∧ Canon a ∧ (body j a).Perm d := by
  induction n generalizing j d with
  | zero =>
    cases d with
    | nil => exact ⟨[],rfl,by simp [Good],by simp [Canon],.refl _⟩
    | cons x d => have := g x (.head _); omega
  | succ n ih =>
    let q := fun x => decide (x < 4*(j+1))
    let lo := d.filter q
    let hi := d.filter (fun x => !(q x))
    have gh : ∀ x ∈ hi, 4*(j+1) ≤ x ∧ x < 4*(j+1+n) := by
      intro x h
      simp [hi,q] at h
      have := g x h.1;omega
    obtain ⟨a,ha,ga,ca,pa⟩ := ih (j+1) hi gh
    let u := lo.map (· - 4*j)
    let c := u.mergeSort (· ≤ ·)
    have pc : c.Perm u := List.mergeSort_perm _ _
    have gc : ∀ x ∈ c, x < 4 := by
      intro x m
      have z := pc.mem_iff.mp m
      simp [u,lo,q] at z
      obtain ⟨y,⟨my,h⟩,rfl⟩ := z
      have := g y my;omega
    have sc : c.Pairwise (· ≤ ·) := by
      simpa [c] using List.sorted_mergeSort (le:=fun x y : Nat => decide (x ≤ y))
        (by simp;intros;omega) (by simp;intros;omega) u
    have cc := sorted_col gc 0 (fun _ _ => Nat.zero_le _) sc
    refine ⟨c::a,by simp [ha],by simp [Good];exact ⟨gc,ga⟩,by simp [Canon,cc];exact ca,?_⟩
    rw [body]
    have back : u.map (4*j+·) = lo := by
      unfold u
      rw [List.map_map]
      refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
      intro x m
      have := g x (List.mem_filter.mp m).1
      simp;omega
    have pp := pc.map (4*j+·)
    rw [back] at pp
    exact (pp.append pa).trans (List.filter_append_perm q d)

theorem body_length (a : Rows) (j : Nat) : (body j a).length = (totals a).sum := by
  induction a generalizing j with
  | nil => rfl
  | cons c a ih =>
    rw [body,List.length_append,List.length_map,ih]
    rfl

theorem extend_reach {g f : Graph} {t : Nat} {d : Bag}
    (h : Reach g t d) (e : ∀ x y, g x y → f x y) : Reach f t d := by
  induction h with
  | here m => exact .here m
  | move q a _ ih => exact .move q (e _ _ a) ih


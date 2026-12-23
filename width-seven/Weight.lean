import Search
set_option autoImplicit false
abbrev W := Array Nat
def wt (w : W) (v : Nat) := w[v]?.getD 0
def cost (w : W) : Bag → Nat
| [] => 0
| x::xs => wt w x + cost w xs
def goodW (ph n : Nat) (w : W) :=
  (List.range (4*(n+1)+1)).all fun x =>
    ((graph ph n)[x]?.getD []).all fun y => wt w y ≤ 2*wt w x

theorem cost_perm {a b : Bag} (p : a.Perm b) (w : W) : cost w a = cost w b := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [cost,h]
  | swap => simp [cost];omega
  | trans _ _ h k => exact h.trans k

theorem bound {ph n t : Nat} {w : W} {d : Bag} (h : goodW ph n w)
    (r : Reach (edge ph n true) t d) : wt w t ≤ cost w d := by
  induction r with
  | here m =>
    rw [cost_perm (List.perm_cons_erase m),cost];omega
  | @move _ x y b p e _ ih =>
    have hx : x < 4*(n+1)+1 := by simp [edge] at e;omega
    have := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h x (List.mem_range.mpr hx)) y (adj_ok e))
    rw [cost_perm p,cost,cost]
    rw [cost] at ih
    omega

def weights (ph n t : Nat) : W :=
  let adj := graph ph n
  let vs := List.range (4*(n+1)+1)
  (List.range 16).foldl (fun w _ => (vs.map fun x =>
    ((adj[x]?.getD []).foldl (fun a y => max a (wt w y/2)) (wt w x))).toArray)
    ((vs.map fun x => if x=t then 65536 else 0).toArray)

abbrev Info := Adj × List (Nat × W)
def info (ph n : Nat) : Info :=
  (graph ph n, (List.range (4*n)).map fun i =>
    let t := 4+i
    let w := weights ph n t
    (t,if goodW ph n w then w else #[]))

def lost (adj : Adj) (t : Nat) (w : W) : Nat → Bag → Bool
| 0,d => !d.contains t
| k+1,d => cost w d < wt w t || (!d.contains t && (distinct d).all fun x =>
  let b := d.erase x
  if b.contains x then
    let rest := b.erase x
    (adj[x]?.getD []).all fun y => lost adj t w k (y::rest)
  else true)

def tables (ph : Nat) := (List.range 13).map (info ph) |>.toArray
theorem lost_ok {ph n t k : Nat} {w : W} {d : Bag} (hw : goodW ph n w) (h : lost (graph ph n) t w k d)
    (l : d.length ≤ k) (p : Reach (edge ph n true) t d) : False := by
  induction k generalizing d with
  | zero =>
    cases p with
    | here m => have := bound hw (Reach.here (g:=edge ph n true) m); simp [lost,m,Nat.not_lt.mpr this] at h
    | move q _ _ => have := q.length_eq; simp at this;omega
  | succ k ih =>
    cases p with
    | here m => have := bound hw (Reach.here (g:=edge ph n true) m); simp [lost,m,Nat.not_lt.mpr this] at h
    | @move _ x y a q e r =>
      have m := mem_distinct (q.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=x::a)))
      have q1 := q.erase x
      rw [List.erase_cons_head] at q1
      have m1 := q1.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=a))
      have q2 := q1.erase x
      rw [List.erase_cons_head] at q2
      rw [lost,Bool.or_eq_true] at h
      rcases h with h|h
      · exact Nat.not_lt.mpr (bound hw (.move q e r)) (of_decide_eq_true h)
      rw [Bool.and_eq_true,List.all_eq_true] at h
      have f := h.2 x m
      simp only [List.contains_iff_mem,m1,if_true,List.all_eq_true] at f
      apply ih (f y (adj_ok e)) _ (r.perm (.cons y q2))
      rw [List.length_cons,q2.length_eq]
      rw [q.length_eq] at l
      simp at l;omega



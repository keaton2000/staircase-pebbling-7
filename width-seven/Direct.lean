import Search
namespace Tiny
def graph (ph n : Nat) : Adj :=
  let vs := List.range (4*(n+1)+1)
  (vs.map fun x => vs.filter (edge ph n false x)).toArray

theorem adj_ok {ph n x y : Nat} (e : edge ph n false x y) : y ∈ (graph ph n)[x]?.getD [] := by
  have h := e
  simp [edge] at h
  have a : x < 4*(n+1)+1 := by omega
  have b : y < 4*(n+1)+1 := by omega
  simp [graph,List.getElem?_eq_getElem,a,b,e]

def blocked (adj : Adj) (t : Nat) : Nat → Bag → Bool
| 0, d => !d.contains t
| k+1, d => !d.contains t && (distinct d).all fun x =>
  let b := d.erase x
  if b.contains x then
    let rest := b.erase x
    (adj[x]?.getD []).all fun y => blocked adj t k (y::rest)
  else true

theorem blocked_ok {ph n t k : Nat} {d : Bag} (h : blocked (graph ph n) t k d)
    (l : d.length ≤ k) (p : Reach (edge ph n false) t d) : False := by
  induction k generalizing d with
  | zero =>
    cases p with
    | here m => simp [blocked,m] at h
    | move q _ _ => have := q.length_eq; simp at this;omega
  | succ k ih =>
    cases p with
    | here m => simp [blocked,m] at h
    | @move _ x y a q e r =>
      have m := mem_distinct (q.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=x::a)))
      have q1 := q.erase x
      rw [List.erase_cons_head] at q1
      have m1 := q1.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=a))
      have q2 := q1.erase x
      rw [List.erase_cons_head] at q2
      rw [blocked,Bool.and_eq_true,List.all_eq_true] at h
      have f := h.2 x m
      simp only [List.contains_iff_mem,m1,if_true,List.all_eq_true] at f
      apply ih (f y (adj_ok e)) _ (r.perm (.cons y q2))
      rw [List.length_cons,q2.length_eq]
      rw [q.length_eq] at l
      simp at l;omega


def excludeAll (ph n : Nat) : Nat → Bag → Bool
| 0,d => (List.range (4*n)).any fun i => real ph (4+i) && blocked (graph ph n) (4+i) d.length d
| k+1,d => (List.range (4*n)).all fun i => excludeAll ph n k ((4+i)::d)

theorem ex_ok {ph n : Nat} (a b : Bag)
    (g : ∀ x ∈ a, 4 ≤ x ∧ x < 4*(n+1))
    (h : excludeAll ph n a.length b) (p : Solves ph n false (a++b)) : False := by
  induction a generalizing b with
  | nil =>
    simp [excludeAll] at h
    obtain ⟨i,hi,q,e⟩ := h
    exact blocked_ok e (Nat.le_refl _) (p _ (by omega) (by omega) q)
  | cons c a ih =>
    have hc := g c (.head _)
    rw [List.length_cons,excludeAll,List.all_eq_true] at h
    have e := h (c-4) (List.mem_range.mpr (by omega))
    rw [show 4+(c-4)=c by omega] at e
    exact ih _ (fun x m => g x (.tail _ m)) e (fun t l u hr => (p t l u hr).perm List.perm_middle)

theorem tiny {ph n k : Nat} (u : Attains ph n k)
    (h : (List.range k).all fun i => excludeAll ph n i []) : Optimal ph n k := by
  refine ⟨u,fun m w => ?_⟩
  obtain ⟨d,rfl,g,p⟩ := w
  apply Nat.le_of_not_lt
  intro low
  exact ex_ok d [] (fun x m => ⟨(g x m).1,(g x m).2.1⟩) (List.all_eq_true.mp h _ (List.mem_range.mpr low)) (by simpa)
end Tiny

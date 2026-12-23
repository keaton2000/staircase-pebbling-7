import Fold
set_option autoImplicit false

def distinct : Bag → Bag
| [] => []
| x::xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct {x : Nat} {a : Bag} (h : x ∈ a) : x ∈ distinct a := by
  induction a with
  | nil => contradiction
  | cons v a ih =>
    rw [distinct]
    split
    · apply ih; rcases List.mem_cons.mp h with rfl|m <;> assumption
    · rcases List.mem_cons.mp h with rfl|m
      · exact .head _
      · exact .tail _ (ih m)

abbrev Adj := Array Bag
def graph (ph n : Nat) : Adj :=
  let vs := List.range (4*(n+1)+1)
  (vs.map fun x => vs.filter (edge ph n true x)).toArray

theorem adj_ok {ph n x y : Nat} (e : edge ph n true x y) : y ∈ (graph ph n)[x]?.getD [] := by
  have h := e
  simp [edge] at h
  have a : x < 4*(n+1)+1 := by omega
  have b : y < 4*(n+1)+1 := by omega
  simp [graph,List.getElem?_eq_getElem,a,b,e]

def cols : Nat → Nat → Rows
| 0,_ => [[]]
| k+1,a => (List.range 4).flatMap fun i =>
    if a ≤ i then (cols k i).map (i::·) else []

def totals (cs : Rows) := cs.map List.length
def mass : Bag → Nat
| [] => 0
| c::cs => mass cs / 2 + c

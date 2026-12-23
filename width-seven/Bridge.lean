import Search
set_option autoImplicit false
def Canon (a : Rows) := ∀ c ∈ a, c ∈ cols c.length 0
structure Possible (ph l : Nat) (a : Rows) (r : Nat) : Prop where
  good : Good a
  canon : Canon a
  win : Wins ph l a r

theorem Possible.next {ph l r : Nat} {a : Rows} {c : Bag}
    (p : Possible ph l (c::a) r) : Possible (flip7 ph) (l/2+c.length) a r :=
  ⟨fun v h => p.good v (.tail _ h), fun v h => p.canon v (.tail _ h),peelL p.good p.win⟩

theorem Possible.cut {ph l : Nat} {a b : Rows} (p : Possible ph l (a++b) 0) :
    Possible ph l a (mass (totals b)) := by
  induction b generalizing a with
  | nil => simpa [mass,totals] using p
  | cons c b ih =>
    have q := ih (a:=a++[c]) (by simpa using p)
    exact ⟨fun v h => q.good v (List.mem_append_left _ h),
           fun v h => q.canon v (List.mem_append_left _ h),peelR q.good q.win⟩


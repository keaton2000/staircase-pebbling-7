import Lower
def dataEnd1_4 : Nat → String
| 0 => "\u0140\u0140"
| _ => ""
theorem okEnd1_4 : ∀ r ∈ List.range 8, end7 1 4 0 2 r (dataEnd1_4 r) = true := by native_decide

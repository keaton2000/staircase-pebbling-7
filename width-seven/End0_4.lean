import Lower
def dataEnd0_4 : Nat → String
| 0 => "\u0140\u0140"
| _ => ""
theorem okEnd0_4 : ∀ r ∈ List.range 8, end7 0 4 0 2 r (dataEnd0_4 r) = true := by native_decide

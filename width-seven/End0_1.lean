import Lower
def dataEnd0_1 : Nat → String
| 1 => "\u0100\u0100\u0141\u0140\u0140\u0140"
| _ => ""
theorem okEnd0_1 : ∀ r ∈ List.range 8, end7 0 1 1 2 r (dataEnd0_1 r) = true := by native_decide

import Lower
def dataEnd1_1 : Nat → String
| 0 => "\u0140\u0140"
| 1 => "\u0100\u0100\u0141\u0140\u0140\u0140\u0141\u0140\u0140\u0140"
| 2 => "\u0100\u0100\u0100\u0100\u0100\u0100\u0100\u0100\u0100\u0100\u0141\u0142\u0141\u0141\u0140\u0140\u0140\u0140\u0140\u0140\u0100\u0142\u0141\u0141\u0100\u0140\u0140\u0100\u0140\u0100"
| _ => ""
theorem okEnd1_1 : ∀ r ∈ List.range 8, end7 1 1 1 3 r (dataEnd1_1 r) = true := by native_decide

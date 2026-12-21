import Indexed

namespace F0029.Indexed.Controls

private def a := SpockIR.Val.atom 3 0
private def b := SpockIR.Val.atom 4 0
private def rows : Table := [[a], [b]]

-- Same ordinal, different nominal identity. An order-only lookup conflates these.
example : (a == b) = true := by decide +kernel
example : targets rows [b, a, b] [(1, 0), (0, 0), (1, 0)] = true := by decide +kernel
-- Missing last witness, missing target, invalid chunk, invalid offset, substituted value.
example : targets rows [a, b] [(0, 0)] = false := by decide +kernel
example : targets [[a]] [b] [(0, 0)] = false := by decide +kernel
example : targets rows [b] [(2, 0)] = false := by decide +kernel
example : targets rows [b] [(1, 1)] = false := by decide +kernel
example : targets [[a], [a]] [b] [(1, 0)] = false := by decide +kernel
example : targets rows [] [(1, 0)] = false := by decide +kernel

end F0029.Indexed.Controls

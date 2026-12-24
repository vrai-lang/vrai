import SemSystem

namespace Frontend
open Surface

/-- Both upstream stages take the same selected name. Failures short-circuit. -/
abbrev Stage := Graph → String → Except String Graph

/-- Original canonical entry positions, including spans and full expressions.
Checked entries feed the loader. Excluded entries carry no safety evidence. -/
structure Metadata where
  checked : List (ModelEntry × Nat)
  excluded : List (ModelEntry × Nat)

structure SafetyProjection where
  graph : Graph
  metadata : Metadata

def compose (modules models : Stage) (g : Graph) (m : String) : Except String Graph := do
  models (← modules g m) m

end Frontend

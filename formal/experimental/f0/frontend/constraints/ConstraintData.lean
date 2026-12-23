import ConstraintCheck
import BoundData

/-! Literals for a replay, read from files an untrusted search wrote. -/

namespace F0.Constrained
open Lean SourceSem

deriving instance ToExpr, ToJson, FromJson for Witness

private def load (α) [FromJson α] (file : String) : IO α := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

elab "constrainedWitness%" : term => do return toExpr (← load Witness "candidate.json")
elab "constrainedStarts%" : term => do return toExpr (← load (List Hint) "starts.json")

/-- The hints of group `k` only, so that a part does not hold the others. -/
elab "constrainedHints% " k:num : term => do
  return toExpr (← load (List (List Hint)) s!"hints{k.getNat}.json")

end F0.Constrained

import V11Witness
import V11Branch

/-!
# What shows a failure, by name

As `lassoReport`, for a property of branching time. Untrusted: a result shows it, and no proof uses it.
-/

namespace F0.V11
open Lean Surface

/-- A start, a path with the first state first, or a run. Each reads back as what was proved. -/
def failingReport (g : Graph) (m : String) : Failing → Except String Json
  | .run l => do return .mkObj [("run", ← lassoReport g m l)]
  | .start v => do
    let .arr #[named] ← states [v] | throw "one state"
    return .mkObj [("start", named)]
  | .path tr => do return .mkObj [("path", ← states tr.reverse)]
where
  states (vs : List V) : Except String Json := do
    let some l := Loop.of vs .stutters | throw "no states"
    (← lassoReport g m l).getObjVal? "states"

end F0.V11

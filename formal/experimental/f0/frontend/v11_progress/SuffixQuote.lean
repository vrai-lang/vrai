import SuffixCheck
import ProgressRead

namespace F0.V11.Progress.Suffix
open Lean Elab Term

/-- The kernel checks the literals against both families from this request. -/
elab "suffixData% " path:str model:str : term => do
  let some data := read (← graphFile path.getString) model.getString
    | throwError "cannot compile the recurrence and its two families"
  return toExpr data

end F0.V11.Progress.Suffix

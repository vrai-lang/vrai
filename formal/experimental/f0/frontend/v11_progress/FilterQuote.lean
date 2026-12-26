import FilterCheck
import ProgressRead

namespace F0.V11.Progress.Filter
open Lean Elab Term

deriving instance ToExpr for Request

/-- Literals for the proof file. The proof checks all three against the source. -/
elab "filterData% " path:str model:str : term => do
  let some (f, js) := read (← graphFile path.getString) model.getString
    | throwError "cannot compile all properties and fairness"
  let [l] := f.clauses | throwError "expected one clause"
  let some rs := js.mapM (fun j => request j.form) | throwError "unsupported property"
  return toExpr (f, l, js, rs)

end F0.V11.Progress.Filter

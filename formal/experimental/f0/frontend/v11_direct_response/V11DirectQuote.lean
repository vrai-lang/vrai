import V11Slice
import V11Direct
import V11ResponseQuote

namespace F0.V11.Response.Direct
open Lean Elab Term

elab "direct% " path:str model:str pos:num idx:num helpers:str : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some qs := Response.read g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported property"
  match fromJson? (α := List Nat) (← fileJson helpers.getString) with
  | .ok indexes =>
    unless indexes.length == qs.length do throwError "wrong number of clauses"
    return toExpr (qs.zip indexes)
  | .error e => throwError "clauses: {e}"

end F0.V11.Response.Direct

namespace F0.V11.Fast
open Lean Elab Command

def withFair : Kind := { bounded with
  space := `F0.V11.FairTable
  claim := ``FairTable.Stepped
  check := ``FairTable.step
  sound := ``FairTable.step_sound
  context := [mkConst `plan] }

elab "slicef " path:str at_:str : command => withFair.slice path.getString at_.getString

end F0.V11.Fast

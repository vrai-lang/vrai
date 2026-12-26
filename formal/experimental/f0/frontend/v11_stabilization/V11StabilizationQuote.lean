import V11StabilizationCert
import V11DirectQuote

namespace F0.V11.Stabilization
open Lean Elab Term
deriving instance ToExpr for Rule

elab "stabilizes% " path:str model:str pos:num idx:num : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some q := Stabilization.read g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported property"
  return toExpr q

elab "ranks% " path:str : term => do
  match Map.ofJson (α := Nat) fromJson? (← fileJson path.getString) with
  | .ok r => return toExpr r
  | .error e => throwError "ranks: {e}"

end F0.V11.Stabilization

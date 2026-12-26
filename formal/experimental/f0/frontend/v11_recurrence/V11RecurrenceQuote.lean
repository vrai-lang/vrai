import V11RecurrenceCert
import V11ConfinedQuote
import CanonicalQuote
import V11TemporalSplit

/-! Quote literals only. Both the model and the rule have to reduce
from the source graph, and every proposed row is checked again. -/

namespace F0.V11.Recurrence
open Lean Elab Term

deriving instance ToExpr for Rule

elab "recurrence% " path:str model:str pos:num idx:num : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some r := readRule g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported recurrence"
  return toExpr r

elab "routes% " path:str : term => do
  match Map.ofJson Way.ofJson (← fileJson path.getString) with
  | .ok ways => return toExpr ways
  | .error e => throwError "routes: {e}"

end F0.V11.Recurrence

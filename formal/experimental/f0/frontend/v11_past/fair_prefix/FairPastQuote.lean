import FairPastCert
import V11PastQuote
import V11FairRefineQuote

/-! Build candidate inputs only. Each use needs a kernel proof of the reader equation. -/
namespace FairPastStatementV11
open Lean Elab Term
deriving instance ToExpr for Input

elab "fairPast% " path:str model:str : term => do
  let _ ← F0.V11.temporalContextFile path.getString model.getString
  match FairPastStatementV11.readFair (← F0.V11.graphFile path.getString) model.getString with
  | some x => return toExpr x
  | none => throwError "not a supported fair past query: {model.getString}"

end FairPastStatementV11

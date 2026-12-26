import WithinRankCert
import FairRankQuote

namespace F0.V11.WithinRank
open Lean Elab Term

elab "within% " path:str model:str : term => do
  let some c := read (← graphFile path.getString) model.getString | throwError "unsupported request"
  return toExpr c

end F0.V11.WithinRank

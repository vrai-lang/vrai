import QRead
import V11TwoQuote
import CanonicalQuote
import SymRead

namespace F0.V11.QInd
open Lean Elab Term

/-- Quote a candidate. Each use checks the equation again in the kernel. -/
elab "qind% " path:str model:str pos:num idx:num : term => do
  let some pair := QInd.read (← graphFile path.getString) model.getString ⟨pos.getNat,idx.getNat⟩ |
    throwError "no quantified reading"
  return toExpr pair

end F0.V11.QInd

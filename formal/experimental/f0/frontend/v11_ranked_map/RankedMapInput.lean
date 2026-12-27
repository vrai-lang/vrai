import SpecRank
import RankedMapCert
import SymReport

/-! Quote the reading and the requested maps separately. The kernel will
re-read them from the graph and check for omissions or reordering. -/
namespace F0.V11.RankedMap
open Lean Elab Term

private def fair : TermElabM FairContext := do
  let some c := WithinRank.read (← Report.source) (← Report.model)
    | throwError "no fair reading"
  return c

elab "fairReading%" : term => return toExpr (← fair)

elab "fairMap% " i:num : term => do
  let some r := (← fair).all[i.getNat]? | throwError "missing map"
  return toExpr r

end F0.V11.RankedMap

namespace F0.V11.SpecRank
open Lean Elab Term
deriving instance ToExpr for Reading

elab "specReading%" : term => do
  let some d := read (← Report.source) (← Report.model) | throwError "no spec ranking"
  return toExpr d
end F0.V11.SpecRank

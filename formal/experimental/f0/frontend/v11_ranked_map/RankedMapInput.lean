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

/-- Without a step property setting, readS uses the original program for
both fields. An explicit listing has its own table, checked separately. -/
def withContext (a : FairContext) (p : Context) : FairContext :=
  let judged := if a.base.steps.setting.isNone then p.base else a.base.steps.table
  { a with base.steps.context := p, base.steps.table := judged }

elab "fairReadingAt%" : term => do
  let a ← fair
  let stub := { a.base.steps.context with base.starts := [] }
  return mkApp (mkConst ``withContext) (toExpr (withContext a stub))

elab "fairMap% " i:num : term => do
  let some (_, _, maps, _) := WithinRank.readRows (← Report.source) (← Report.model)
    | throwError "no fair reading"
  let some r := maps[i.getNat]? | throwError "missing map"
  return toExpr r

end F0.V11.RankedMap

namespace F0.V11.SpecRank
open Lean Elab Term
deriving instance ToExpr for Reading

elab "specReading%" : term => do
  let some d := read (← Report.source) (← Report.model) | throwError "no spec ranking"
  return toExpr d
end F0.V11.SpecRank

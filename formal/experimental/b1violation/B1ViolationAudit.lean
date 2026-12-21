import B1ViolationRows
import B0V1Inventory

namespace B1.V1.Violation.Audit
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

def verify (root : Name) (needed : List Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let deps ← constants env root
  for n in needed do
    unless deps.contains n do throwError "missing {n} in {root}"
  for n in [`sorryAx,`B1.Named.check,`B1.Named.four,`SourceSem.checkSafe] do
    if deps.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ActionExports,`ActionReplay,`PredicateExports,`PredicateControls,
        `ProductionExports,`ProductionControls,`ProductionReplay,`B1SetupControls,
        `B1LoadControls,`B1BridgeExamples,`B1BridgeControls,`B1SafetyControls,`B1Named,
        `B1ReplayKernel,`B1ViolationExport,`B1ViolationControls].contains m then
      throwError "fixture or named gate {m} in {root}"

def scan := [``Safety.facts,``Safety.Slots.noGap,``SourceSem.diagnose,``F0029.Finite.diagnose,
  ``Production.Plan.order,``Production.Order.position,``Safety.namedIndex,``compare]

def path := [``Production.starts,``Bridge.Pairing.checked,``Bridge.Correspondence.backward,
  ``Bridge.Correspondence.edge,``Bridge.valueInj,``Safety.localAgreement,``Pipeline.IsTrace,
  ``F0029.Finite.accepts,``F0029.Finite.certify,``SourceSem.checkReplay,``named,``reconstruct] ++ scan

run_cmd verify ``named scan
run_cmd verify ``total (``Safety.Slots.atIndex :: ``F0029.Machine.Checked.request :: scan)
run_cmd verify ``produced path
run_cmd verify ``captured ([``Projects.unique,``F0029.RustSearch.coreRows,``F0029.RustSearch.sourceRows,
  ``projectRows,``SourceSem.Replay,``SourceSem.checkReported_iff,``SourceSem.agreeAt] ++ path)

end B1.V1.Violation.Audit

import B1Safety
import B0V1Inventory

namespace B1.V1.Safety.Audit
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

def verify (root : Name) (needed : List Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let deps ← constants env root
  for n in needed do
    unless deps.contains n do throwError "missing {n} in {root}"
  for n in [`sorryAx,`B1.Named.check,`F0029.Finite.diagnose,`F0029.Finite.accepts,
      `SourceSem.checkSafe,`SourceSem.checkReplay,`SourceSem.checkReported] do
    if deps.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ActionExports,`ActionReplay,`PredicateExports,`PredicateControls,
        `ProductionExports,`ProductionControls,`ProductionReplay,`B1SetupControls,
        `B1LoadControls,`B1BridgeExamples,`B1BridgeControls,`B1SafetyControls].contains m then
      throwError "fixture {m} in {root}"

def rowPath := [``Production.Plan.allRows,``Production.Plan.order,``Production.Plan.inline,
  ``Actions.Transition.run,``F0029.Machine.Checked.successors,``F0029.Machine.Checked.observations,
  ``SourceSem.diagnose,``SourceSem.diagnose_explains,``Slots.clean,``Slots.noGap,``RowFacts.iff_local]

def safetyPath := [``localAgreement,``globalChecks,``Bridge.Pairing.checkedInit,
  ``F0029.Machine.Checked.assumptions,``Bridge.Pairing.checked,``Bridge.Pairing.reach,
  ``Bridge.Correspondence.forward,``Bridge.Correspondence.backward,``Bridge.memDedup,
  ``Production.Plan.load,``SourceSem.Safe,``Pipeline.Safe] ++ rowPath

run_cmd verify ``localAgreement rowPath
run_cmd verify ``safe_iff safetyPath
run_cmd verify ``source_iff (``F0029.Machine.Checked.safe_iff :: safetyPath)

end B1.V1.Safety.Audit

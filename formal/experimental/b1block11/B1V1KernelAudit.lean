import B1V1Verify
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace B1.V1.Scheduled.Audit
open Lean F0029.B0.V1.Inventory

set_option maxHeartbeats 64000000

def path := [``Wrapper.confirmed,``components,``observation,``inventory,``assess,
  ``CertifiedRun.continuationFree,``classify,``Production.starts,``Fuel.compared,
  ``Named.four,``required,``attach,``RowAdapter.aligned,``RowAdapter.bridge,``Violation.captured,
  ``SourceSem.checkReported,``Cover.checked,``Cover.coreCheck,``SourceSem.checkSafe,``coverSource,
  ``Paired.checked,``Checked.source,``Surface.Check.checkModel]

def checkRoot (root : Name) (needed : List Name) (generic := true) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let used ← constants env root
  for n in needed do
    unless used.contains n do throwError "missing {n} at {root}"
  for n in [`sorryAx,`B1.Named.check,`B1.V1.Leaf.Covered,`B1.V1.Receiver.Batch.walk,
      ``validate,`B1.V1.Scheduled.Sample.project,`B1.V1.Scheduled.Sample.trial] do
    if used.contains n then throwError "unexpected {n} at {root}"
  for (m,_) in ← imports env root do
    if [`B1V1Fixtures,`B1V1Samples,`B1V1Controls,`B1V1KernelTests,`B1V1GateControls,
        `B1RowExamples,`B1ViolationExamples,`B1SafeExamples,`ProductionExports].contains m ||
        (generic && [`B1V1Pins,`B1V1Matrix,`B1V1Recheck,`B1OrdinaryTactic].contains m) then
      throwError "unexpected module {m} at {root}"
  for ax in ← collectAxioms root do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} at {root}"

run_cmd checkRoot ``Certifies.layout_unique [``Bound.unique]
run_cmd checkRoot ``Certifies.unique [``Certifies.layout_unique,``SourceSem.EngineNames]
run_cmd checkRoot ``Matrix.lossless [``Matrix.read,``Matrix.decodeWire,``layoutOf,``components] false
run_cmd checkRoot ``Kernel.establish path
run_cmd checkRoot ``Verified.verdict [``Certifies,``SourceSem.Safe,``SourceSem.Replay]
run_cmd checkRoot ``Run.verified ([``Kernel.establish,``Sample.reclassified,
  ``Pins.die,``Pins.meter,``Pins.rotor,``Run.diePlain,``Run.meterPlain,``Run.rotorPlain,``B1Feas.worklist,``B1.OrdinaryProof.mark] ++ path) false
run_cmd checkRoot ``Run.outcomes [``Run.verified,``Run.reports,``Sample.reports,``Verified.verdict] false

end B1.V1.Scheduled.Audit

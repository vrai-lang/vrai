import B1RowScheduled
import B0V1Inventory

namespace B1.V1.RowAdapter.Audit
open Lean F0029.B0.V1.Inventory

set_option maxHeartbeats 64000000

def verify (root : Name) (needed : List Name) (downstream : Bool) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let deps ← constants env root
  for n in needed do
    unless deps.contains n do throwError "missing {n} in {root}"
  -- The existing IR replay uses InTy for bounds. Neither proof of
  -- shape may depend on it, since a mismatched shape can satisfy it.
  if !downstream && deps.contains ``Pipeline.Lowering.InTy then
    throwError "row shape depends on InTy in {root}"
  for n in [`sorryAx,`B1.Named.check] do
    if deps.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ActionExports,`B1ReplayKernel,`B1SafetyControls,`B1ViolationControls,`B1ViolationExport,
        `B1V1Samples,`B1V1ScheduledControls,`B1RowExamples,`B1RowControls].contains m then
      throwError "fixture {m} in {root}"
    if !downstream && [`B1Named,`B1V1Admission,`B1V1Named].contains m then
      throwError "downstream dependency {m} in {root}"

def fieldDeps := [``layout_ok,``fields,``compatible,``Pipeline.Lowering.stateTy,
  ``Pipeline.Lowering.vtB,``Pipeline.Lowering.vt_of,``Pipeline.Lowering.bkL_eq_map,
  ``F0029.RustSearch.sourceState,``Receiver.Matches,``Violation.RowLink]

def traceDeps := [``project,``Violation.captured,``Scheduled.Replayed.finite,
  ``Scheduled.Replayed.mapped,``Scheduled.Replayed.source,``SourceSem.checkReported_sound,
  ``SourceSem.agreeAt,``SourceSem.EngineNames,``Violation.Projects.unique] ++ fieldDeps

run_cmd verify ``rowLink fieldDeps false
run_cmd verify ``project (``rowLink :: ``F0029.RustSearch.sourceRows :: fieldDeps) false
run_cmd verify ``bridge traceDeps true
run_cmd verify ``checked ([``Scheduled.required,``CertifiedRun.continuationFree,
  ``B1.Named.four,``B1.Fuel.compared,``F0029.RustSearch.replayB,``Pipeline.Witness.replayNamedInvC,
  ``F0029.Finite.accepts,``SourceSem.checkReported] ++ traceDeps) true

end B1.V1.RowAdapter.Audit

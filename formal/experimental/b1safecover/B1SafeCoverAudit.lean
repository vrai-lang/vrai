import B1SafeCover
import B0V1Inventory

namespace B1.V1.Scheduled.Cover.Audit
open Lean F0029.B0.V1.Inventory

set_option maxHeartbeats 64000000

-- Inspect constants as well as imports. FeasRows imports the old
-- validator for shared types, but this proof cannot call its entry point.
run_cmd do
  let root := ``checked
  requireClean root root.toString
  let env ← getEnv
  let deps ← constants env root
  for n in [``Admission,``B1Feas.Rows.loadedProgram,``CertifiedRun.continuationFree,
      ``RowAdapter.aligned,``RowAdapter.project,``F0029.RustSearch.sourceRows,
      ``F0029.RustSearch.coreRows,``Fuel.compared,``B1Feas.Rows.closure,
      ``CertifiedRun.cover,``CertifiedRun.cover_ok,``CertifiedRun.safe,
      ``F0029.RustSearch.ordered,``List.Perm,``F0029.Finite.accepts,``F0029.Finite.certify,
      ``SourceSem.checkSafe,``SourceSem.closedSafe_closure,``SourceSem.closure_safe] do
    unless deps.contains n do throwError "missing {n} in {root}"
  for n in [`sorryAx,``F0029.RustSearch.Inputs,``F0029.RustSearch.validateRows,
      ``Pipeline.Lowering.checkLowering,``SourceSem.explore,``SourceSem.reach] do
    if deps.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`B1V1Samples,`B1V1Fixtures,`B1V1Packet,`B1V1Controls,`B1V1Named,`B1RowExamples,
        `B1RowControls,`B1SafeCoverExamples,`B1SafeCoverControls].contains m then
      throwError "unexpected import {m} in {root}"

end B1.V1.Scheduled.Cover.Audit

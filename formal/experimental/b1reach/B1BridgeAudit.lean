import B1Bridge
import B0V1Inventory

namespace B1.V1.Bridge.Audit
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

-- Check the whole composition, not just names in the exported type.
run_cmd do
  let root := ``connect
  requireClean root root.toString
  let env ← getEnv
  let deps ← constants env root
  for n in [``LoadProof.close,``LoadProof.Loaded.lookups,``Actions.fromFrame,
      ``PreLoad.beforeLoad,``singleton,``Origin.plans,``Actions.Start.run,``Actions.Transition.run,
      ``Receiver.record,``Receiver.value,``recordInj,``valueInj,``memDedup,``SourceSem.successors,
      ``SourceSem.Reachable,``TypedTLA.Reachable,``Pairing.reach,``Pairing.edges,``Pairing.actual,
      ``Pairing.ready,``Pairing.checked,``F0029.Machine.Checked.initial,``F0029.Machine.Checked.load_eq,
      ``F0029.Machine.Checked.starts,``F0029.Machine.Checked.follows] do
    unless deps.contains n do throwError "missing {n} in {root}"
  for n in [`B1.agrees,`B1.Named.check,`F0029.Machine.produce,`SourceSem.checkSafe,
      `SourceSem.checkReplay,`sorryAx] do
    if deps.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ActionExports,`ActionReplay,`ActionControls,`B1BridgeExamples,`B1BridgeControls,
        `B1LoadControls,`B1PreControls,`B1SetupControls,`PourGraph].contains m then
      throwError "fixture {m} in {root}"

end B1.V1.Bridge.Audit

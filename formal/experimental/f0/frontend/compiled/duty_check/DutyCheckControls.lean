import DutyCheck
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.DutyCheck
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``tabulate, ``found, ``memo, ``memo_eq, ``sameWay,
      ``sameWay_eq, ``sameWays, ``sameWays_eq, ``Look, ``Rows,
      ``raw, ``marked, ``available, ``marksFrom, ``marksFrom_eq,
      ``observe, ``observe_eq, ``continued, ``remember,
      ``remember_eq, ``Shared, ``direct, ``share, ``share_eq,
      ``target, ``arcs, ``arcs_eq, ``answers, ``pick, ``pick_eq,
      ``evaluated, ``evaluated_eq, ``part,
      ``part_eq, ``parts, ``parts_eq, ``product, ``product_eq,
      ``diagnose, ``diagnose_eq, ``replayWith, ``replay_eq, ``firstWays, ``closed, ``held,
      ``checkRead, ``check, ``checkRead_eq, ``check_eq, ``check_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

-- Even an unsorted proposal cannot change a miss into a different value.
#guard (memo (tabulate id (.node .leaf (.int 3) (.node .leaf (.int 1) .leaf))) id (.int 1)).same (.int 1)
#guard !sameWays (.node .leaf (.int 0) (.step 1 (.int 1)) .leaf)
  (.node .leaf (.int 0) (.step 2 (.int 1)) .leaf)

end F0.V11.Compiled.DutyCheck

import OddsMany
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.OddsMany

set_option Elab.async false

open Lean in
run_cmd do
  for root in [``replayOdds_sound, ``walk_sound, ``walk_complete, ``source_order,
      ``empty_refused, ``report_sound, ``report_complete, ``unique_goal, ``no_conflict] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.Compiled.OddsMany

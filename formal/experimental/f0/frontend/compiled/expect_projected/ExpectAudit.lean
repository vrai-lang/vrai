import ExpectCheck
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Expect
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``check, ``check_sound, ``check_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.Compiled.Expect

import SpecializationChainRules
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.Chain

open Lean Elab Command in
run_cmd do
  for decl in [``scan,
               ``exhausted,
               ``Runs.checked,
               ``joinLoop,
               ``recordAll,
               ``flattened,
               ``Probe.read,
               ``Types.check] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms scan
#print axioms exhausted
#print axioms Runs.checked
#print axioms joinLoop
#print axioms recordAll
#print axioms flattened
#print axioms Probe.read
#print axioms Types.check

end Independence.Chain

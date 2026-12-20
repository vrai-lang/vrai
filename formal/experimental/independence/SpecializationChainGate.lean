import SpecializationChainLengths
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
               ``Types.check,
               ``Typed.lower,
               ``rows,
               ``ofBody,
               ``Well.recorded,
               ``Well.resources,
               ``Well.stable,
               ``Well.observations,
               ``originals,
               ``tripleWell,
               ``tripleObservations,
               ``mixedRecords,
               ``rejectLocalJoins,
               ``Lengths.everyLength,
               ``Lengths.atLimit] do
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
#print axioms Typed.lower
#print axioms rows
#print axioms ofBody
#print axioms Well.recorded
#print axioms Well.resources
#print axioms Well.stable
#print axioms Well.observations
#print axioms originals
#print axioms tripleWell
#print axioms tripleObservations
#print axioms mixedRecords
#print axioms rejectLocalJoins
#print axioms Lengths.everyLength
#print axioms Lengths.atLimit

end Independence.Chain

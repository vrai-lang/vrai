import SpecializationInstances
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Structural SI-05 audit. This gate has no dependency on the direct
per-family execution proofs in SpecializationProduction. -/
namespace Independence.Body

open Lean Elab Command in
run_cmd do
  for decl in [``Derives.probe, ``Derives.check, ``run_effect, ``run_foreign,
               ``Valid.lower, ``finishTwo, ``observe_run, ``allocation,
               ``deriveRows, ``Well.derive, ``Well.recorded, ``Well.resources,
               ``Well.stable, ``Well.observations, ``deepWell, ``originals,
               ``extraWell] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms Derives.probe
#print axioms Derives.check
#print axioms run_effect
#print axioms run_foreign
#print axioms Valid.lower
#print axioms finishTwo
#print axioms observe_run
#print axioms allocation
#print axioms deriveRows
#print axioms Well.derive
#print axioms Well.recorded
#print axioms Well.resources
#print axioms Well.stable
#print axioms Well.observations
#print axioms deepWell
#print axioms originals
#print axioms extraWell

end Independence.Body

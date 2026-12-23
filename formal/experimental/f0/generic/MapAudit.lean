import MapPilot
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean TupleProof.FiniteMap in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``predicate_eval, ``guard_eval, ``unaffected, ``preserve_pairs,
      ``run_good, ``establish, ``fromMap, ``Pilot.safe, ``Pilot.coverage,
      ``Pilot.omitted_alternative, ``Pilot.weakened_guard] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"

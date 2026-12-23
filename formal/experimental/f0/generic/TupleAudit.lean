import TupleAtoms
import TuplePilot
import TupleControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean TupleProof in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``All.use, ``Write.correct, ``transition, ``establish, ``fromRead,
      ``direct, ``methods, ``directStrong, ``methodsStrong, ``corpus, ``small, ``million,
      ``handshake, ``overflow, ``noninductive, ``reachable,
      ``clock_safe, ``pulse_safe, ``clock_input, ``start_limit, ``wrong_wrap, ``omitted, ``selected_overflow,
      ``interface_safe, ``interface_input, ``omitted_member, ``invalid_atom, ``broken_guard, ``wrong_bound] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"

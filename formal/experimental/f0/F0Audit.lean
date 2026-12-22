import F0Pilot
import F0Corpus
import F0Controls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``F0.safe, ``F0.transition, ``F0.establish, ``F0.fromRead,
      ``F0.direct_safe, ``F0.methods_safe, ``F0.weak_unresolved, ``F0.overflow,
      ``F0.invalid_start, ``F0.refusals, ``F0.direct_strengthened, ``F0.methods_strengthened,
      ``F0.failed_implication, ``F0.corpus_safe, ``F0.corpus_controls] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"

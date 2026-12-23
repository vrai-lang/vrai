import MatchControls
import FiniteSearch
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean SemEvalMatch SemEvalMatch.Controls SemSystemV2 F0029.B0.V1.Inventory in
run_cmd do
  for root in [``compare_eq, ``last_key, ``run_render, ``eval_render,
      ``run_compatible, ``eval_compatible, ``action_correspondence, ``expression_correspondence,
      ``safe_iff, ``violation_iff, ``compatible, ``Frontend.Finite.sound,
      ``nonexhaustive, ``wrongOwner, ``unknownKey, ``shadow, ``firstWins, ``wildcardWins,
      ``selectedFault, ``strictWildcard, ``expressionFault, ``duplicates, ``original,
      ``tamperedSpec, ``tamperedPolicy] do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    logInfo m!"{root}: {axioms}"
    requireClean root root.toString
    let used ← constants (← getEnv) root
    for n in [``SourceSem.reach, ``SourceSem.findTrace, ``SourceSem.search, ``SourceSem.explore,
        ``Frontend.Finite.propose] do
      if used.contains n then throwError "search dependency {n}"

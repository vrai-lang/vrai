import Context
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory in
run_cmd do
  unless (← IO.FS.readFile "candidate.json") == (toJson Context.witness).compress do
    throwError "candidate drift"
  for root in [``Context.verified, ``Context.controls] do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    logInfo m!"{root}: {axioms}"
    requireClean root root.toString
    let used ← constants (← getEnv) root
    for n in [``SourceSem.search, ``SourceSem.explore, ``LoadedFinite.proposeLoaded] do
      if used.contains n then throwError "search dependency {n}"
    for n in [``F0.Loading.read, ``SemSystemV2.lower] do
      unless used.contains n do throwError "missing dependency {n}"

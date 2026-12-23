import ExpandedControls
import ExpandedSearch
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory in
def auditExpanded (root : Name) : Inspect Unit := do
  let axioms ← collectAxioms root
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"{root}: {axioms}"
  requireClean root root.toString
  let used ← constants (← getEnv) root
  for n in [``SourceSem.reach, ``SourceSem.findTrace, ``SourceSem.search, ``SourceSem.explore,
      ``Frontend.Finite.propose, ``Frontend.Expanded.search, ``Frontend.Expanded.propose] do
    if used.contains n then throwError "search dependency {n}"

open ExpandedControls in
run_cmd do
  for root in [``ExpandedSystem.compatible, ``Frontend.Expanded.sound, ``Frontend.Expanded.verified,
      ``keyOnly, ``lowKey, ``highKey, ``valueBound, ``unreadValue, ``badLookup, ``badUpdate,
      ``orComplete, ``orIncomplete, ``orWrong, ``namedFirst, ``namedOutside, ``namedIncomplete,
      ``namedWrong, ``namedField, ``literalDomain, ``wrongBinder, ``shadowedAtom] do
    auditExpanded root

import BoundSearch
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory

/-- Second readers and searches forbidden from audited proof closures. -/
def bannedSecondReaders : List Name := [``SourceSem.load, ``SourceSem.readFrame, ``F0.Loading.read,
  ``SemSystemV2.lower, ``Frontend.Expanded.select, ``SourceSem.reach, ``SourceSem.findTrace,
  ``SourceSem.search, ``SourceSem.explore, `Frontend.Finite.propose, `Frontend.Expanded.propose,
  `Frontend.Expanded.search, ``Frontend.BoundFinite.bfs, ``Frontend.BoundFinite.propose]

/-- Untrusted search modules forbidden from audited import closures. -/
def bannedSearchImports : List Name := [`FiniteSearch, `ExpandedSearch, `BoundSearch, `Witness]

def auditBound (root : Name) (expected : List Name) : Inspect Unit := do
  let axs ← collectAxioms root
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"{root}: {axs}"
  requireClean root root.toString
  let used ← constants (← getEnv) root
  for n in bannedSecondReaders do
    if used.contains n then throwError "second reader or search {n}"
  for (m,_) in ← imports (← getEnv) root do
    if bannedSearchImports.contains m then
      throwError "search import {m}"
  for n in expected do
    unless used.contains n do throwError "missing proof dependency {n}"

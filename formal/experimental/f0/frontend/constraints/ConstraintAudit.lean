import ConstraintSearch
import B0V1Inventory
import Lean.Util.CollectAxioms

/-! The gate for one proof root: standard axioms, no legacy constant or import,
no search, and every checker the claim is said to rest on. -/

open Lean F0029.B0.V1.Inventory

def auditConstrained (root : Name) (expected : List Name) : Inspect Unit := do
  let axs ← collectAxioms root
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  requireClean root root.toString
  let used ← constants (← getEnv) root
  for n in [``SourceSem.load, ``SourceSem.readFrame, ``SemSystemV2.lower, ``SourceSem.reach,
      ``SourceSem.findTrace, ``SourceSem.search, ``SourceSem.explore,
      ``Frontend.BoundFinite.bfs, ``Frontend.BoundFinite.propose,
      ``F0.Constrained.search, ``F0.Constrained.propose] do
    if used.contains n then throwError "second reader or search {n}"
  for (m,_) in ← imports (← getEnv) root do
    if [`FiniteSearch,`ExpandedSearch,`BoundSearch,`ConstraintSearch].contains m then
      throwError "search import {m}"
  for n in expected do
    unless used.contains n do throwError "missing proof dependency {n}"
  logInfo m!"AUDIT {root} {axs}"

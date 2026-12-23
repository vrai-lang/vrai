import Pilot
import BoundAudit

/-! The checks of `auditBound`, with one walk of the proof closure instead
    of two and no inventory files. `exercise.py` runs both gates on the
    same roots and compares their counts. -/
namespace Pilot
open Lean F0029.B0.V1.Inventory

/-- Second readers and searches. The same names as `auditBound`. -/
def banned : List Name := [``SourceSem.load, ``SourceSem.readFrame, ``F0.Loading.read,
  ``SemSystemV2.lower, ``Frontend.Expanded.select, ``SourceSem.reach, ``SourceSem.findTrace,
  ``SourceSem.search, ``SourceSem.explore, `Frontend.Finite.propose, `Frontend.Expanded.propose,
  `Frontend.Expanded.search, ``Frontend.BoundFinite.bfs, ``Frontend.BoundFinite.propose]

def audit (root : Name) (expected : List Name) (excluded : List Name := []) : Inspect Unit := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? root | throwError "expected theorem {root}"
  for ax in ← collectAxioms root do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  let used ← constants env root
  let mut old : Nat := 0
  for n in used do
    if legacy n || legacy (← owner env n) then old := old + 1
  let modules := (← imports env root).map Prod.fst
  let loaded := modules.filter legacy
  logInfo m!"{root}: {used.size} constants ({old} banned), {modules.size} imports ({loaded.size} banned)"
  unless old == 0 do throwError "legacy constants from {root}"
  unless loaded.isEmpty do throwError "legacy imports from {root}: {loaded}"
  for n in banned ++ excluded do
    if used.contains n then throwError "second reader, search or enumeration {n}"
  for m in [`FiniteSearch,`ExpandedSearch,`BoundSearch,`PilotSearch,`Witness] do
    if modules.contains m then throwError "search import {m}"
  for n in expected do
    unless used.contains n do throwError "missing proof dependency {n}"

def Strategy.engine : Strategy → Name
  | .finite => ``Frontend.BoundFinite.canonical
  | .tuple _ => ``TupleProof.establishContext
  | .map _ => ``TupleProof.FiniteMap.establishContext
  | .dispatch _ => ``TupleProof.Dispatch.establishContext
  | .scatter => ``TupleProof.Scatter.establish
  | .timer => ``TupleProof.Timer.establish

/-- A symbolic root must not contain finite closure or replay. -/
def Strategy.excludes : Strategy → List Name
  | .finite => []
  | _ => [``F0.Canonical.finiteSafe, ``F0.Canonical.finiteViolation, ``F0.Canonical.closure]

def expected (s : Strategy) : List Name :=
  [s.engine, ``SourceDraft.Claim, ``SourceDraft.fromCanonical, ``F0.Canonical.read,
    ``F0.Canonical.Context.diagnostic, ``F0.Canonical.Reached, ``F0.Canonical.Context.path]

/-- Compare the compiled candidate and the packet with a second read of the
    inputs, then audit the theorem. Only this writes `audited.json`. -/
def release (root : Name) (w : Option Frontend.Finite.Witness) : Inspect Unit := do
  let c ← select
  let actual := (packet c w).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  unless (← IO.FS.readFile "candidate.json") == (toJson w).compress do throwError "candidate changed"
  let s := strategy c w
  audit root (expected s) s.excludes
  IO.FS.writeFile "audited.json" actual

end Pilot

import Pilot
import Restrict
import B0V1Inventory
import Lean.Util.CollectAxioms

/-! The gate for one job. It restates the claim from a second read of the
inputs, audits the theorem in one walk of its closure, and only then writes
`audited.json`. `exercise.py` compares its counts with the shared gates. -/
namespace Release
open Lean Elab F0029.B0.V1.Inventory

/-- Second readers and searches, by name or by namespace. -/
def banned : List Name := [``SourceSem.load, ``SourceSem.readFrame, ``F0.Loading.read,
  ``SemSystemV2.lower, ``Frontend.Expanded.select, `SourceSem.reach, `SourceSem.findTrace,
  `SourceSem.search, `SourceSem.explore, `Frontend.Finite.propose, `Frontend.Expanded.propose,
  `Frontend.Expanded.search, `Frontend.BoundFinite.bfs, `Frontend.BoundFinite.propose,
  `F0.V11.Search, `F0.Constrained.search, `F0.Constrained.propose, `Select]

def searches : List Name := [`FiniteSearch, `ExpandedSearch, `BoundSearch, `ConstraintSearch,
  `V11Search, `LimitScan, `Witness, `Select]

def audit (root : Name) (expected excluded : List Name) : Inspect Unit := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? root | throwError "expected theorem {root}"
  for ax in ← collectAxioms root do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  let used ← constants env root
  let mut old : Nat := 0
  let mut found : Nat := 0
  for n in used do
    let home ← owner env n
    if legacy n || legacy home then old := old + 1
    if banned.any (·.isPrefixOf n) || searches.contains home then found := found + 1
  let modules := (← imports env root).map Prod.fst
  let loaded := modules.filter legacy
  let searched := modules.filter searches.contains
  logInfo m!"{root}: {used.size} constants ({old} banned), {modules.size} imports ({loaded.size} banned)"
  logInfo m!"{root}: legacy {old}/{loaded.size}, search {found}/{searched.size}"
  unless old == 0 && loaded.isEmpty do throwError "legacy dependency of {root}"
  unless found == 0 && searched.isEmpty do throwError "second reader or search under {root}"
  for n in excluded do if used.contains n then throwError "enumeration {n}"
  for n in expected do
    unless used.contains n do throwError "missing proof dependency {n}"

def engine : Pilot.Strategy → Name
  | .tuple _ => ``TupleProof.establishContext
  | .map _ => ``TupleProof.FiniteMap.establishContext
  | .dispatch _ => ``TupleProof.Dispatch.establishContext
  | .scatter => ``TupleProof.Scatter.establish
  | .timer => ``TupleProof.Timer.establish

/-- What the packet file says it is. Nothing trusts it before `release`. -/
def field (name : String) : IO String := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjValAs? String name))

/-- The statement this job may publish, from the inputs and the evidence. -/
elab "claim%" : term => do
  let stx ← match ← field "semantics" with
    | "v1.1" => match (← F0.V11.certificate "cert.json").failure with
      | none => `(F0.V11.Safe (inputGraph% "graph.json") modelName% coverageOf%)
      | some _ => `(F0.V11.Violation (inputGraph% "graph.json") modelName% coverageOf%
          (trace% "cert.json") (failure% "cert.json"))
    | "v1.0.1" => `(SourceDraft.Claim (inputGraph% "graph.json") modelName%
        (Pilot.scope (SourceDraft.omitted $(mkIdent `Job.context.plan))) []
        $(mkIdent `Job.context.plan.pending) .safe)
    | "constrained-finite/1" => `(SourceDraft.ClaimC (inputGraph% "graph.json") modelName%
        draftScope% filters% $(mkIdent `Job.context.base.plan.pending)
        (Restrict.outcome constrainedWitness%))
    | other => throwError "unknown semantics {other}"
  Term.elabTerm stx (some (.sort .zero))

/-- Rebuild the packet from the inputs and the evidence. A file that says
    anything else is refused. -/
def release (root : Name) : Inspect Unit := do
  let g ← Report.input
  let model ← Report.model
  let (plan,filters) ← IO.ofExcept (F0.Constrained.prepare g model)
  let scope := Report.scope plan (Restrict.settings filters)
  let (packet,needs,excluded) : Report.Packet × List Name × List Name ← match ← field "semantics" with
    | "v1.1" => do
      let c ← F0.V11.certificate "cert.json"
      pure (⟨model,"v1.1","replay",scope,c.failure,c.states.length⟩,
        [``F0.V11.read, ``F0.V11.Program.look,
          if c.failure.isNone then ``F0.V11.closed_safe else ``F0.V11.broken_sound], [])
    | "v1.0.1" => do
      let some s := Pilot.strategy (← Pilot.select) | throwError "no symbolic rule"
      pure (⟨model,"v1.0.1",s.name,scope,none,0⟩,
        [engine s, ``SourceDraft.Claim, ``SourceDraft.fromCanonical, ``F0.Canonical.read,
          ``F0.Canonical.Context.diagnostic, ``F0.Canonical.Reached, ``F0.Canonical.Context.path],
        [``F0.Canonical.finiteSafe, ``F0.Canonical.finiteViolation, ``F0.Canonical.closure])
    | _ => do
      let w : F0.Constrained.Witness ← IO.ofExcept
        (Json.parse (← IO.FS.readFile "candidate.json") >>= fromJson?)
      pure (⟨model,F0.Constrained.policy,"replay",scope,w.failure,w.states.flatten.length⟩,
        [``SourceDraft.ClaimC, ``F0.Constrained.read, ``F0.Constrained.diagnostic,
          if w.failure.isNone then ``F0.Constrained.closure else ``F0.Constrained.violation], [])
  let actual := (toJson packet).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  audit root needs excluded
  IO.FS.writeFile "audited.json" actual

end Release

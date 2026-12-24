import Pilot
import V11Slice
import V11Span
import V11FastC
import SymInduct
import B0V1Inventory
import Lean.Util.CollectAxioms

/-! The gate for one job. It restates the claim from a second read of the
inputs, audits the theorem in one walk of its closure, and only then writes
`audited.json`. `exercise.py` compares its counts with the shared gates. -/
namespace Release
open Lean Elab F0029.B0.V1.Inventory

/-- Second readers and searches, by name or by namespace. -/
def banned : List Name := [``SourceSem.load, ``SourceSem.readFrame, ``F0.Loading.read,
  ``SemSystemV2.lower, `Frontend.Expanded.select, `SourceSem.reach, `SourceSem.findTrace,
  `SourceSem.search, `SourceSem.explore, `Frontend.Finite.propose, `Frontend.Expanded.propose,
  `Frontend.Expanded.search, `Frontend.BoundFinite.bfs, `Frontend.BoundFinite.propose,
  `F0.V11.Search, `F0.V11.engineTrace, `F0.V11.decodeValue, `F0.V11.Hint, `F0.V11.Sym.Make, `Select]

def searches : List Name := [`FiniteSearch, `ExpandedSearch, `BoundSearch, `V11Search,
  `V11Witness, `V11Hint, `SymHint, `LimitScan, `Witness, `Select]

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

/-- What a symbolic proof goes through: the source around its unlisted starts, those starts, and the
    step. -/
def symbolicNeeds : List Name := [``F0.V11.Sym.safe, ``F0.V11.Sym.init_sound, ``F0.V11.Sym.check_sound,
  ``F0.V11.Sym.step_sound, ``F0.V11.Loads.AroundC, ``F0.V11.Loads.boundC]

/-- Proofs by a list of states. A symbolic proof has none of them under it. -/
def closures : List Name := [``F0.V11.closed_safe, ``F0.V11.safe, ``F0.V11.closedC, ``F0.V11.safeC,
  ``F0.V11.Fast.safe, ``F0.V11.FastC.closed, ``F0.V11.FastC.safe]

/-- What the packet file says it is. Nothing trusts it before `release`. -/
def field (name : String) : IO String := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjValAs? String name))

/-- The statement this job may publish, from the inputs and the evidence. -/
elab "claim%" : term => do
  let stx ← match ← field "semantics" with
    | "v1.1" => do
      let failure ← match ← Report.evidence with
        | .replay => pure (← F0.V11.certificate "cert.json").failure
        | .symbolic => pure none
      let out ← match failure with
        | none => `(.safe)
        | some _ => `(.violation (trace% "cert.json") (failure% "cert.json"))
      `(SourceStatementV11.Claim (inputGraph% "graph.json") modelName% scope% slots%
        (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) $out)
    | "v1.0.1" => `(SourceDraft.Claim (inputGraph% "graph.json") modelName%
        (Pilot.scope (SourceDraft.omitted $(mkIdent `Job.context.plan))) []
        $(mkIdent `Job.context.plan.pending) .safe)
    | other => throwError "unknown semantics {other}"
  Term.elabTerm stx (some (.sort .zero))

/-- Rebuild the packet from the inputs and the evidence. A file that says
    anything else is refused. -/
def release (root : Name) : Inspect Unit := do
  let model ← Report.model
  let (plan,filters) ← Report.plan
  let scope := Report.scope plan filters
  let (packet,needs,excluded) : Report.Packet × List Name × List Name ← match ← field "semantics" with
    | "v1.1" => do
      let evidence ← Report.evidence
      let (strategy,failure,states) ← match evidence with
        | .replay => do
          let c ← F0.V11.certificate "cert.json"
          pure ("replay", c.failure, c.states.length)
        | .symbolic => do
          unless Report.eligible model filters (← Report.attempt) do
            throwError "no certificate, and no symbolic proof for this source"
          pure ("symbolic", none, 0)
      let needs := match Report.route evidence scope failure states, failure, filters with
        | .slots, _, _ => [``F0.V11.Fast.safe]
        | .slotsC, _, _ => [``F0.V11.FastC.safe]
        | .spans, _, _ => [``F0.V11.replayed]
        | .spansC, _, _ => [``F0.V11.replayedC]
        | .symbolic, _, _ => symbolicNeeds
        | .whole, some _, _ => [``F0.V11.broken_sound]
        | .whole, none, [] => [``F0.V11.closed_safe]
        | .whole, none, _ => [``F0.V11.closedC]
      pure (⟨model,"v1.1",strategy,scope,failure,states⟩,
        [``SourceStatementV11.claim, ``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ needs,
        match evidence with | .symbolic => closures | .replay => [])
    | _ => do
      let some s := Pilot.strategy (← Pilot.select) | throwError "no symbolic rule"
      pure (⟨model,"v1.0.1",s.name,scope,none,0⟩,
        [engine s, ``SourceDraft.Claim, ``SourceDraft.fromCanonical, ``F0.Canonical.read,
          ``F0.Canonical.Context.diagnostic, ``F0.Canonical.Reached, ``F0.Canonical.Context.path],
        [``F0.Canonical.finiteSafe, ``F0.Canonical.finiteViolation, ``F0.Canonical.closure])
  let actual := (toJson packet).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  audit root needs excluded
  IO.FS.writeFile "audited.json" actual

end Release

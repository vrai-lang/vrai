import Report
import V11Slice
import V11Span
import V11FastC
import V11RefineFast
import V11TemporalFast
import V11Witness
import SymEdge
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
  `F0.V11.Search, `F0.V11.Ieee.readFloat, `F0.V11.engineTrace, `F0.V11.decodeValue,
  `F0.V11.engineLasso, `F0.V11.encodeValue, `F0.V11.lassoReport, `F0.V11.Hint, `F0.V11.Sym.Make, `Select]

def searches : List Name := [`FiniteSearch, `ExpandedSearch, `BoundSearch, `V11Search,
  `V11RefineSearch, `V11HandleSearch, `V11AssumeSearch, `V11AssumeHint, `V11SpecializeSearch, `V11TemporalSearch, `V11FloatWire,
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

/-- What a symbolic proof goes through: the source around its unlisted starts, those starts, and the
    step. -/
def symbolicNeeds : List Name := [``F0.V11.Sym.safe, ``F0.V11.Sym.init_sound, ``F0.V11.Sym.check_sound,
  ``F0.V11.Sym.step_sound, ``F0.V11.Loads.AroundC, ``F0.V11.Loads.boundC]

/-- The same about the steps. The properties are a second load, on a table of their own, so neither the
    binding of that load nor the reading of a step may be missing. -/
def symbolicStepNeeds : List Name := [``F0.V11.Sym.safeS, ``F0.V11.Sym.edge_sound, ``F0.V11.Sym.AroundS,
  ``F0.V11.Sym.boundS, ``F0.V11.Sym.covers, ``F0.V11.readS_of, ``F0.V11.StepContext.judge,
  ``F0.V11.StepContext.judge_starts, ``F0.V11.StepContext.holds_within]

/-- Proofs by a list of states. A symbolic proof has none of them under it. -/
def closures : List Name := [``F0.V11.closed_safe, ``F0.V11.safe, ``F0.V11.closedC, ``F0.V11.safeC,
  ``F0.V11.Fast.safe, ``F0.V11.FastC.closed, ``F0.V11.FastC.safe, ``F0.V11.safeS,
  ``F0.V11.StepContext.holds_tree, ``F0.V11.insideC, ``F0.V11.inside, ``F0.V11.Held,
  ``F0.V11.safeR, ``F0.V11.closedR, ``F0.V11.holds_tree, ``F0.V11.Refines]

/-- What a proof goes through that every selected request holds: the starts, the states and the raw steps. -/
def mapNeeds : Report.Route → List Name
  | .slots => [``F0.V11.Fast.safeR]
  | .slotsC => [``F0.V11.FastC.safeR]
  | .whole => [``F0.V11.opensAll, ``F0.V11.Refines]
  | _ => []

/-- The theorems that a proof of this route goes through. -/
def needs (steps constrained failed : Bool) : Report.Route → List Name
  | .slots => if steps then [``F0.V11.Fast.safe, ``F0.V11.Fast.safeS] else [``F0.V11.Fast.safe]
  | .slotsC => if steps then [``F0.V11.FastC.safe, ``F0.V11.FastC.safeS] else [``F0.V11.FastC.safe]
  | .spans => [``F0.V11.replayed]
  | .spansC => [``F0.V11.replayedC]
  | .edge => [``F0.V11.brokenS_sound, ``F0.V11.violationS]
  | .map => [``F0.V11.brokenR_sound, ``F0.V11.violationR]
  | .lasso => [``F0.V11.TemporalContext.refutes_sound, ``F0.V11.violationT]
  | .symbolic => if steps then symbolicNeeds ++ symbolicStepNeeds else symbolicNeeds
  | .whole => match failed, constrained with
    | true, _ => [``F0.V11.broken_sound]
    | false, false => if steps then [``F0.V11.closed_safe, ``F0.V11.Tree.safeS] else [``F0.V11.closed_safe]
    | false, true => if steps then [``F0.V11.closedC, ``F0.V11.Tree.safeSC] else [``F0.V11.closedC]

/-- What a claim about the properties goes through: the reading with the fairness, and for those that hold a proof
    that a fair behavior goes on from every state and that none breaks the property. -/
def judgedNeeds : TemporalStatementV11.Outcome → List Name
  | .holds _ => [``F0.V11.readT, ``F0.V11.answers, ``F0.V11.safeT_nil, ``F0.V11.holdsT_of, ``F0.V11.proves,
      ``F0.V11.closes_sound, ``F0.V11.sat_all]
  | _ => [``F0.V11.readT, ``F0.V11.answers]

/-- What the packet file says it is. Nothing trusts it before `release`. -/
def field (name : String) : IO String := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjValAs? String name))

/-- The statement this job may publish, from the inputs and the evidence. If it covers step properties it
    is the one that names them. If the model has `refines` it is the one that names every request, by the
    finite route. If the evidence decides a property it is the one that names every property. A failing step, request
    or property has no other statement. -/
elab "claim%" : term => do
  let said ← field "semantics"
  unless said == "v1.1" do throwError "unknown semantics {said}"
  if (← Report.form) matches .assumptions _ then
    return ← Term.elabTerm (← `(AssumeStatementV11.Claim (inputGraph% "graph.json") modelName% assumptions% uncovered%
      assumeOutcome%)) (some (.sort .zero))
  let out ← match (← Report.shown).1 with
    | none => `(.safe)
    | some (.state _) => `(.violation (trace% "cert.json") (failure% "cert.json"))
    | some (.step _) => `(.stepViolation (edgeTrace% "edge.json") (edgeFailure% "edge.json"))
    | some (.map _) => `(.refinementViolation (mapTrace% "map.json") (mapFailure% "map.json"))
    | some (.property _) => `(.refuted failingAt% failingOn%)
  if (← Report.handlers).isSome then
    return ← Term.elabTerm (← `(LanguageStatementV11.Claim (inputGraph% "graph.json") modelName%
      (.handled bindings% sourceScope% sourceSlots% $out))) (some (.sort .zero))
  if (← Report.generics).isSome then
    return ← Term.elabTerm (← `(LanguageStatementV11.Claim (inputGraph% "graph.json") modelName%
      (.generic copies% idle% scope% slots% (SourceStatementV11.pendingOf (genericOf%).graph modelName%) $out)))
      (some (.sort .zero))
  if let some judged ← Report.judged then
    let out ← if judged.out matches .holds _ then `(.holds holding%) else pure out
    return ← Term.elabTerm (← `(TemporalStatementV11.Claim (inputGraph% "graph.json") modelName% scope% slots% listing%
      standings% (TemporalStatementV11.pendingOf (inputGraph% "graph.json") modelName% $out) answers% $out))
      (some (.sort .zero))
  let stx ← match ← Report.asked, ← Report.steps with
    | some _, _ => `(RefineStatementV11.Claim (inputGraph% "graph.json") modelName% .finite scope% slots% listing%
        standings% (RefineStatementV11.pendingOf (inputGraph% "graph.json") modelName% .finite $out) $out)
    | none, none => `(SourceStatementV11.Claim (inputGraph% "graph.json") modelName% scope% slots%
        (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) $out)
    | none, some _ => `(StepStatementV11.Claim (inputGraph% "graph.json") modelName% scope% slots% listing%
        (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) $out)
  Term.elabTerm stx (some (.sort .zero))

/-- What a claim about the assumptions goes through: the reading without states, and what each entry means. -/
def assumeNeeds : F0.V11.AssumeOutcome → List Name
  | .assumptionsChecked => [``F0.V11.checkedU]
  | .assumptionFalse _ => [``F0.V11.failsU]
  | .assumptionFault _ => [``F0.V11.faultsU]

/-- Whatever is about states. No claim about assumptions has any of it under it. -/
def stateful : List Name := [``F0.V11.readC, ``F0.V11.Context, ``F0.V11.SafeC, ``F0.V11.ViolationC,
  ``SourceDraft.Scope.Full, ``SourceStatementV11.claim, ``StepStatementV11.claim, ``RefineStatementV11.claim,
  ``LanguageStatementV11.Claim, ``TemporalStatementV11.claim]

/-- The same for a model without states. It has no certificate of states. -/
def releaseAssumptions (root : Name) : Inspect Unit := do
  for name in ["cert.json", "edge.json", "map.json", "lasso.json", "temporal.json", "sym.json"] do
    if ← System.FilePath.pathExists name then throwError "states of a model without any"
  let out ← Report.assumeOutcome
  let actual := (toJson (← Report.assumePacket out)).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  audit root ([``AssumeStatementV11.claimU, ``F0.V11.readA, ``F0.V11.evalU] ++ assumeNeeds out) stateful
  IO.FS.writeFile "audited.json" actual

/-- Rebuild the packet from the inputs and the evidence. A file that says
    anything else is refused. -/
def release (root : Name) : Inspect Unit := do
  if (← Report.form) matches .assumptions _ then return ← releaseAssumptions root
  if ← System.FilePath.pathExists "assume.json" then throwError "assumptions of a model with states"
  let handlers ← Report.handlers
  let generics ← Report.generics
  let model ← Report.model
  let (_,filters) ← Report.plan
  let steps ← Report.steps
  let asked ← Report.asked
  let scope ← Report.claimed
  let evidence ← Report.evidence
  let (failure,states) ← Report.shown
  let judged ← Report.judged
  let temporal ← judged.mapM fun j => do
    let named ← match j.out with
      | .refuted _ l => some <$> IO.ofExcept (F0.V11.lassoReport (← Report.input) model l)
      | _ => pure none
    Report.temporal j named
  -- A claim that has the requests is about the steps as well, whether or not the model has properties.
  let stepped := steps.isSome || asked.isSome
  let strategy ← match evidence with
    | .replay | .edge | .map | .lasso => pure "replay"
    | .symbolic => do
      unless Report.eligible model filters (← Report.attempt) do
        throwError "no certificate, and no symbolic proof for this source"
      pure "symbolic"
  let route := Report.route evidence scope stepped failure.isSome states
  let needs := needs stepped (!filters.isEmpty) failure.isSome route ++
    (if asked.isSome && failure.isNone then [``F0.V11.safeR, ``F0.V11.holds_tree] ++ mapNeeds route else []) ++ (judged.map (judgedNeeds ·.out)).getD []
  let lifted := if handlers.isSome then
    [``LanguageStatementV11.handled, ``F0.V11.Handle.normalize, ``F0.V11.Handle.BoundH] else if generics.isSome then
    [``LanguageStatementV11.generic, ``F0.V11.Specialize.specialize, ``F0.V11.Specialize.BoundG] else []
  let statement := if judged.isSome then [``TemporalStatementV11.claim, ``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
    else if asked.isSome then [``RefineStatementV11.claim, ``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
    else if steps.isSome then [``StepStatementV11.claim, ``F0.V11.readS] else [``SourceStatementV11.claim]
  let packet : Report.Packet :=
    ⟨model,"v1.1",strategy,← Report.settled scope,handlers,generics,steps,
      Report.refinements asked failure,temporal,failure,states⟩
  let actual := (toJson packet).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  audit root (lifted ++ statement ++ [``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ needs)
    (match evidence with | .symbolic => closures | .replay | .edge | .map | .lasso => [])
  IO.FS.writeFile "audited.json" actual

end Release

import Report
import V11Slice
import V11Span
import V11FastC
import V11RefineFast
import V11TemporalFast
import V11FairRefineCert
import V11Witness
import SymEdge
import SymRefine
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
  `V11RefineSearch, `V11HandleSearch, `V11AssumeSearch, `V11AssumeHint, `V11SpecializeSearch, `V11TemporalSearch, `V11ComposeSearch,
  `V11FairRefineSearch, `V11FloatWire, `V11Witness, `V11Hint, `SymHint, `LimitScan, `Witness, `Select]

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
def symbolicNeeds : List Name := [``F0.V11.Sym.covers, ``F0.V11.Sym.init_sound, ``F0.V11.Sym.check_sound,
  ``F0.V11.Sym.step_sound, ``F0.V11.Loads.AroundC, ``F0.V11.Loads.boundC]

/-- The same about the steps. The properties are a second load, on a table of their own, so neither the
    binding of that load nor the reading of a step may be missing. -/
def symbolicStepNeeds : List Name := [``F0.V11.Sym.safeS, ``F0.V11.Sym.edge_sound, ``F0.V11.Sym.AroundS,
  ``F0.V11.Sym.boundS, ``F0.V11.Sym.covers, ``F0.V11.readS_of, ``F0.V11.StepContext.judge,
  ``F0.V11.StepContext.judge_starts, ``F0.V11.StepContext.holds_within]

/-- The same about the requests: each of them from the source with a table of its own, and then the states, the starts
    and the raw steps. -/
def symbolicMapNeeds : List Name := [``F0.V11.Sym.AroundR, ``F0.V11.Sym.boundR, ``F0.V11.Sym.MapCheck.holds,
  ``F0.V11.Sym.seenGoal_sound, ``F0.V11.Sym.openedGoal_sound, ``F0.V11.Sym.movedGoal_sound, ``F0.V11.readR_of,
  ``F0.V11.Refined.holds_within, ``F0.V11.safeR_of_safeS]

/-- Proofs by a list of states. A symbolic proof has none of them under it. -/
def closures : List Name := [``F0.V11.closed_safe, ``F0.V11.safe, ``F0.V11.closedC, ``F0.V11.safeC,
  ``F0.V11.Fast.safe, ``F0.V11.FastC.closed, ``F0.V11.FastC.safe, ``F0.V11.safeS,
  ``F0.V11.StepContext.holds_tree, ``F0.V11.insideC, ``F0.V11.inside, ``F0.V11.Held,
  ``F0.V11.safeR, ``F0.V11.closedR, ``F0.V11.holds_tree, ``F0.V11.Refines]

/-- What a proof goes through that every selected request holds: the starts, the states and the raw steps. -/
def mapNeeds : Report.Route → List Name
  | .slots => [``F0.V11.safeR, ``F0.V11.holds_tree, ``F0.V11.Fast.safeR]
  | .slotsC => [``F0.V11.safeR, ``F0.V11.holds_tree, ``F0.V11.FastC.safeR]
  | .whole => [``F0.V11.safeR, ``F0.V11.holds_tree, ``F0.V11.opensAll, ``F0.V11.Refines]
  | .symbolic => symbolicMapNeeds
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
  | .clause => [``F0.V11.FairContext.refutes_sound, ``F0.V11.violationF]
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

/-- What a claim about the fair requests goes through: the reading of every fairness with its binders. For those that
    hold also the starts and the steps of each, and a proof that a fair behavior goes on from every state and that
    each keeps every clause. No other theorem shows a failing start or step of one. -/
def fairNeeds : FairRefineStatementV11.Outcome → List Name
  | .holds .. => [``F0.V11.readF, ``F0.V11.rows, ``F0.V11.closed_safe, ``F0.V11.Tree.safeS, ``F0.V11.safety_all,
      ``F0.V11.holds_tree, ``F0.V11.opensAll, ``F0.V11.Refines, ``F0.V11.holdsF, ``F0.V11.provesF_of,
      ``F0.V11.closes_sound, ``F0.V11.keeps_of, ``F0.V11.readT, ``F0.V11.safeT_nil]
  | .refuted .. => [``F0.V11.readF, ``F0.V11.rows, ``F0.V11.FairContext.refutes_sound, ``F0.V11.violationF]
  | .violation .. => [``F0.V11.readF, ``F0.V11.rows, ``F0.V11.brokenR_sound, ``F0.V11.unsafeF]
  | .older _ => []

/-- What the packet file says it is. Nothing trusts it before `release`. -/
def field (name : String) : IO String := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjValAs? String name))

/-- The statement this job may publish, from the inputs and the evidence. If it covers step properties it
    is the one that names them. If the model has `refines` it is the one that names every request, by the
    finite route. A model with a normal form of its own has the one that names what the passes used up, with every place
    in the source. If the evidence decides a property it is the one that names every property, and if it decides a request
    whose spec states a fairness, the one that names every fairness too. A failing step, request, property or clause has
    no other statement. -/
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
    | some (.clause ..) => `(.refuted clauseAt% clausePlace% clauseOn%)
  if (← Report.composed).isSome then
    let placed ← match (← Report.shown).1 with
      | some (.map _) => `(.refinementViolation (mapTrace% "map.json") sourceFailure%)
      | _ => pure out
    return ← Term.elabTerm (← `(ComposeStatementV11.Claim (inputGraph% "graph.json") modelName% .finite idle% bindings%
      sourceScope% sourceSlots% sourceListing% sourceStandings%
      (ComposeStatementV11.pendingOf normalOf% modelName% .finite $out) $placed)) (some (.sort .zero))
  if let some fair ← Report.fairly then
    let out ← match fair.out with
      | .holds .. => `(.holds keptProperties% keptRequests%)
      | .violation .. => `(.violation (mapTrace% "map.json") (mapFailure% "map.json"))
      | _ => pure out
    return ← Term.elabTerm (← `(FairRefineStatementV11.Claim (inputGraph% "graph.json") modelName% scope% slots%
      listing% standings% fairs% (FairRefineStatementV11.pendingOf (inputGraph% "graph.json") modelName% $out) answers%
      $out)) (some (.sort .zero))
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
  ``LanguageStatementV11.Claim, ``TemporalStatementV11.claim, ``ComposeStatementV11.claim, ``FairRefineStatementV11.claim]

/-- The same for a model without states. It has no certificate of states. -/
def releaseAssumptions (root : Name) : Inspect Unit := do
  for name in ["cert.json", "edge.json", "map.json", "lasso.json", "temporal.json", "clause.json", "fair.json", "sym.json"] do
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
  let fairly ← Report.fairly
  let fair ← fairly.mapM fun f => do
    let named ← match f.out with
      | .refuted _ _ l => some <$> IO.ofExcept (F0.V11.lassoReport (← Report.input) model l)
      | _ => pure none
    Report.fair f (asked.getD []) named
  -- A claim that has the requests is about the steps as well, whether or not the model has properties.
  let stepped := steps.isSome || asked.isSome
  -- By induction the properties are a load of their own, which a model without any does not have.
  let judging := if evidence matches .symbolic then steps.isSome else stepped
  let strategy ← match evidence with
    | .replay | .edge | .map | .lasso | .clause => pure "replay"
    | .symbolic => do
      unless Report.eligible model filters (← Report.attempt) do
        throwError "no certificate, and no symbolic proof for this source"
      pure "symbolic"
  let route := Report.route evidence scope stepped failure.isSome states fairly.isSome
  let needs := if let some f := fairly then fairNeeds f.out ++ (judged.map (judgedNeeds ·.out)).getD [] else
    needs judging (!filters.isEmpty) failure.isSome route ++
    (if asked.isSome && failure.isNone then mapNeeds route else []) ++
    (match evidence, asked, steps with
      | .symbolic, none, _ => [``F0.V11.Sym.safe]
      | .symbolic, some _, none => [``F0.V11.Sym.safeR]
      | .symbolic, some _, some _ => [``F0.V11.Sym.safeSR]
      | _, _, _ => []) ++ (judged.map (judgedNeeds ·.out)).getD []
  let lifted := if (← Report.composed).isSome then
    [``ComposeStatementV11.claim, ``F0.V11.Compose.compose, ``F0.V11.Compose.BoundQ] else []
  let statement := if fairly.isSome then
      [``FairRefineStatementV11.claim, ``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
    else if judged.isSome then [``TemporalStatementV11.claim, ``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
    else if asked.isSome then [``RefineStatementV11.claim, ``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
    else if steps.isSome then [``StepStatementV11.claim, ``F0.V11.readS] else [``SourceStatementV11.claim]
  let packet ← Report.sourced
    ⟨model,"v1.1",strategy,scope,handlers,generics,steps,
      Report.refinements asked failure fairly,temporal,fair,failure,states⟩
  let actual := (toJson packet).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  audit root (lifted ++ statement ++ [``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ needs)
    (match evidence with | .symbolic => closures | .replay | .edge | .map | .lasso | .clause => [])
  IO.FS.writeFile "audited.json" actual

end Release

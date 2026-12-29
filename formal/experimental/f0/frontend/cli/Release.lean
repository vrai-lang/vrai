import Report
import SymReport
import KeyEvidence
import V11Slice
import V11Span
import V11FastC
import V11RefineFast
import V11TemporalFast
import V11FairRefineCert
import V11Witness
import SymEdge
import SymRefine
import V11BehaviorCert
import V11OrbitCert
import V11PastCert
import V11BranchCert
import V11BranchWitness
import V11ProbCert
import V11ConfinedFast
import RankAudit
import SpecRankAudit
import ProgressAudit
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
  `F0.V11.Search, `F0.V11.OrbitSearch, `F0.V11.PastInduct.Propose, `F0.V11.Ieee.readFloat, `F0.V11.engineTrace, `F0.V11.decodeValue,
  `F0.V11.engineLasso, `F0.V11.encodeValue, `F0.V11.lassoReport, `F0.V11.failingReport, `F0.V11.Hint, `F0.V11.Sym.Make, `Select]

def searches : List Name := [`FiniteSearch, `ExpandedSearch, `BoundSearch, `V11Search,
  `V11RefineSearch, `V11HandleSearch, `V11AssumeSearch, `V11AssumeHint, `V11SpecializeSearch, `V11TemporalSearch, `V11TemporalLinear, `V11ComposeSearch,
  `V11FairRefineSearch, `V11LinkImportsSearch, `V11BehaviorSearch, `V11OrbitSearch, `V11PastSearch, `V11BranchSearch, `V11ProbSearch, `V11ConfinedSearch, `V11RecurrenceSearch,
  `V11FloatWire, `V11Witness, `V11PastPropose,
  `V11BranchWitness, `V11Hint, `SymHint, `KeyRequest, `RankHint, `LimitScan, `Witness, `Select]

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

/-- A proof of the past covers the initial bits, the stutter and every raw step. -/
def historyNeeds : List Name := symbolicNeeds ++ [``F0.V11.PastInduct.safeP, ``F0.V11.PastInduct.read_empty,
  ``F0.V11.PastInduct.begin_sound, ``F0.V11.PastInduct.stutter_sound, ``F0.V11.PastInduct.transition_sound,
  ``F0.V11.memo_sat, ``F0.V11.safeT_nil]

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
  ``F0.V11.safeR, ``F0.V11.closedR, ``F0.V11.holds_tree, ``F0.V11.Refines, ``F0.V11.provesP, ``F0.V11.holdsP_in]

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
  | .miss => [``F0.V11.PastContext.refutes_sound, ``F0.V11.violationP]
  | .exit => [``F0.V11.ConfinedContext.breaks_sound, ``F0.V11.violationQ]
  | .round => [``F0.V11.ConfinedContext.refutes_sound, ``F0.V11.lassoQ]
  | .clause => [``F0.V11.FairContext.refutes_sound, ``F0.V11.violationF]
  | .orbit => if failed then [``F0.V11.violationO, ``F0.V11.brokenO_sound, ``F0.V11.broken_sound, ``F0.V11.lift]
    else [``F0.V11.safeO, ``F0.V11.closedO_sound, ``F0.V11.lookO]
  | .symbolic => if steps then symbolicNeeds ++ symbolicStepNeeds else symbolicNeeds
  | .whole => match failed, constrained with
    | true, _ => [``F0.V11.broken_sound]
    | false, false => if steps then [``F0.V11.closed_safe, ``F0.V11.Tree.safeS] else [``F0.V11.closed_safe]
    | false, true => if steps then [``F0.V11.closedC, ``F0.V11.Tree.safeSC] else [``F0.V11.closedC]

/-- What a property that holds goes through, state by state: a fair behavior goes on from every state, and no fair run
    breaks it. -/
def holdingNeeds : List Name := [``F0.V11.holdsT_each, ``F0.V11.judged_each, ``F0.V11.goes_on_sound, ``F0.V11.sat_each]

/-- What a claim about the properties goes through: the reading with the fairness, and for those that hold a proof
    that a fair behavior goes on from every state and that none breaks the property. -/
def judgedNeeds : TemporalStatementV11.Outcome → List Name
  | .holds _ => [``F0.V11.readT, ``F0.V11.answers, ``F0.V11.safeT_nil] ++ holdingNeeds
  | _ => [``F0.V11.readT, ``F0.V11.answers]

/-- What a claim about the past and deadlines goes through: their own reading beside the older one, and for those that
    hold a proof of each over a list of states. No other theorem says so of an older property beside them. -/
def recallingNeeds : PastStatementV11.Outcome → List Name
  | .holds ks _ => [``F0.V11.safeP_nil, ``F0.V11.safeT_nil, ``F0.V11.holdsP_in, ``F0.V11.provesP, ``F0.V11.holdsP_of] ++
      (if ks.isEmpty then [] else holdingNeeds)
  | _ => []

/-- What a claim about branching time goes through: the model is safe with the older properties that hold, and then a proof
    of each here over a list of states. That one fails needs the list too, and has a theorem of its own. -/
def forkingNeeds : BranchStatementV11.Outcome → List Name
  | .holds ks ps _ => [``F0.V11.safeW_nil, ``F0.V11.safeP_nil, ``F0.V11.safeT_nil, ``F0.V11.holdsW_in, ``F0.V11.provesW,
      ``F0.V11.Branch.value_iff] ++
      (if ks.isEmpty then [] else holdingNeeds) ++
      (if ps.isEmpty then [] else [``F0.V11.holdsP_in, ``F0.V11.provesP, ``F0.V11.holdsP_of])
  | .refuted .. => [``F0.V11.safeP_nil, ``F0.V11.safeT_nil, ``F0.V11.violationW_in, ``F0.V11.failsW,
      ``F0.V11.BranchContext.shown_sound, ``F0.V11.Branch.value_iff]
  | .older _ => []

/-- What a claim about properties within constraints goes through: for those that hold, that the list has every state within
    the constraints, that a fair behavior goes on from each, and the proof of every part. -/
def confiningNeeds : ConfinedStatementV11.Outcome → List Name
  | .holds _ => [``F0.V11.safeQ_nil, ``F0.V11.holdsQ, ``F0.V11.provesQ, ``F0.V11.closesQ_sound,
      ``F0.V11.ConfinedContext.owesAll_sound]
  | _ => []

/-- What a claim about chances goes through: the model is safe, and then the numbers of each property here, over a list of the
    states. One that fails needs the same, and has a theorem of its own. -/
def chancingNeeds : ProbStatementV11.Outcome → List Name
  | .holds _ => [``F0.V11.safeD_nil, ``F0.V11.safeP_nil, ``F0.V11.safeT_nil, ``F0.V11.holdsD_in, ``F0.V11.provesD,
      ``F0.V11.Odds.sound]
  | .refuted .. => [``F0.V11.safeP_nil, ``F0.V11.safeT_nil, ``F0.V11.violationD_in, ``F0.V11.failsD, ``F0.V11.Odds.sound]
  | .older _ => []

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

/-- What a claim by the one reading of the fairness goes through. For what holds, the starts and the steps of every
    request, that a fair behavior goes on from every state, and the proof of each property and each request. -/
def behaviorNeeds : BehaviorStatementV11.Outcome → List Name
  | .holds ps ks => [``F0.V11.baseB, ``F0.V11.closed_safe, ``F0.V11.Tree.safeS, ``F0.V11.holds_tree, ``F0.V11.opensAll,
      ``F0.V11.Refines, ``F0.V11.closes_sound] ++
      (if ps.isEmpty then [] else [``F0.V11.checkedPropertyB, ``F0.V11.provesBehavior,
        ``F0.V11.propertyB, ``F0.V11.proves, ``F0.V11.sat_all, ``F0.V11.judged_each, ``F0.V11.sat_suffixes, ``F0.V11.sat_each,
        ``F0.V11.Form.sat_conjuncts, ``F0.V11.goes_on_sound]) ++
      (if ks.isEmpty then [] else [``F0.V11.requestB, ``F0.V11.provesF_of, ``F0.V11.keeps_of])
  | .refuted .. => [``F0.V11.violationB, ``F0.V11.TemporalContext.refutes_sound, ``F0.V11.BehaviorContext.Sees]
  | .broken .. => [``F0.V11.brokenB, ``F0.V11.FairContext.refutes_sound, ``F0.V11.BehaviorContext.Sees, ``F0.V11.Goal.Sees]
  | .violation .. => [``F0.V11.unsafeB, ``F0.V11.brokenR_sound]
  | .older _ => []

/-- What a proof of each statement goes through, whatever its route: the theorem that makes the claim, and the readers of
    all that it names. -/
def roots : Report.Statement → List Name
  | .assumptions => [``AssumeStatementV11.claimU, ``F0.V11.readA, ``F0.V11.evalU]
  | .source => [``SourceStatementV11.claim]
  | .step => [``StepStatementV11.claim, ``F0.V11.readS]
  | .refine => ``RefineStatementV11.claim :: requests
  | .temporal => ``TemporalStatementV11.claim :: requests
  | .past => ``PastStatementV11.claim :: past
  | .branch => ``BranchStatementV11.claim :: branching
  | .prob => [``ProbStatementV11.claim, ``F0.V11.readD, ``F0.V11.questions] ++ branching
  | .confined => [``ConfinedStatementV11.claim, ``F0.V11.readQ, ``F0.V11.confined, ``F0.V11.answers] ++ requests
  | .fairRefine => ``FairRefineStatementV11.claim :: requests
  | .behavior => behavior
  | .compose => composed ++ ``RefineStatementV11.claim :: requests
  | .imports => [``ComposeStatementV11.import_flat, ``F0.V11.Import.flatten] ++ composed ++
      ``RefineStatementV11.claim :: requests
  | .placedBehavior => [``PlacedBehaviorStatementV11.claim, ``F0.V11.Import.flatten, ``F0.V11.Compose.compose,
      ``F0.V11.Compose.BoundQ] ++ behavior
  | .orbit => [``OrbitStatementV11.claim, ``F0.V11.readO]
  | .ranking => rankNeeds
  | .specRank => symNeeds ++ SpecRankAudit.needs
  | .fairReach => [`FairReachStatementV11.describe, `F0.V11.FairReach.readQuestion, `F0.V11.FairReach.accepts,
      `F0.V11.FairReach.proved, `F0.V11.BranchInduct.covers]
  | .excluded => [`ExcludedStatementV11.proved, `ExcludedStatementV11.accepts,
      `F0.V11.legal_sound, `F0.V11.hidden_step, `F0.V11.Program.slots, `F0.V11.readC]
  | .recurrence => [`RecurrenceStatementV11.claim, `F0.V11.readQ, `F0.V11.Recurrence.readRule,
      `F0.V11.Recurrence.checked, `F0.V11.Recurrence.continuation, `F0.V11.Recurrence.recurrent]
  | .progress => symNeeds ++ ProgressAudit.progress
where
  requests : List Name := [``F0.V11.placed, ``F0.V11.readR, ``F0.V11.readS]
  branching : List Name := [``F0.V11.readW, ``F0.V11.branched] ++ past
  past : List Name := [``F0.V11.readP, ``F0.V11.timely, ``F0.V11.readT, ``F0.V11.answers] ++ requests
  behavior : List Name := [``BehaviorStatementV11.claim, ``F0.V11.readB, ``F0.V11.behaviors] ++ requests
  composed : List Name := [``ComposeStatementV11.claim, ``F0.V11.Compose.compose, ``F0.V11.Compose.BoundQ]

/-- What the packet file says it is. Nothing trusts it before `release`. -/
def field (name : String) : IO String := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjValAs? String name))

/-- The claim that this job may publish, from the inputs and the evidence. `Report.statement` picks the statement, and
    everything that it names is read again. -/
elab "claimFor% " graph:term:max covered:term:max : term => do
  let said ← field "semantics"
  unless said == "v1.1" do throwError "unknown semantics {said}"
  let statement ← Report.statement
  let failure ← if statement == .assumptions then pure none else Prod.fst <$> Report.shown
  let out ← match failure with
    | none => `(.safe)
    | some (.state _) => `(.violation (trace% "cert.json") (failure% "cert.json"))
    | some (.step _) => `(.stepViolation (edgeTrace% "edge.json") (edgeFailure% "edge.json"))
    | some (.map _) => `(.refinementViolation (mapTrace% "map.json") (mapFailure% "map.json"))
    | some (.property _) => `(.refuted failingAt% failingOn%)
    | some (.clause ..) => `(.refuted clauseAt% clausePlace% clauseOn%)
  -- The same with the failure of a request at its place in the source.
  let placed ← match failure with
    | some (.map _) => `(.refinementViolation (mapTrace% "map.json") sourceFailure%)
    | _ => pure out
  let kept ← `(.holds keptProperties% keptRequests%)
  let stx ← match statement with
    | .assumptions => `(AssumeStatementV11.Claim $graph modelName% assumptions% uncovered%
        assumeOutcome%)
    | .specRank => throwError "spec ranking requires its own symbolic audit"
    | .fairReach => throwError "fair reachability requires its own audit"
    | .excluded => throwError "excluded successor requires its own audit"
    | .recurrence => throwError "conditional recurrence requires its own audit"
    | .progress => throwError "progress requires its own settled theorem and symbolic audit"
    | .orbit => do
      let out ← match failure with
        | none => `(.safe (count% "orbit.json"))
        | some _ => `(.violation (lifted% "orbit.json") (orbitfailure% "orbit.json"))
      `(OrbitStatementV11.Claim $graph modelName% $covered symmetryOf%
        (SourceStatementV11.pendingOf $graph modelName%) $out)
    | .ranking => `(RankingStatementV11.Claim $graph modelName% $covered slots% rankings% rankSource%
        (SourceStatementV11.pendingOf $graph modelName%))
    | .placedBehavior => do
      let (out, at_) ← match failure with
        | none => pure (kept, ← `(.holds sourceKeptProperties% sourceKeptRequests%))
        | some (.property _) => pure (out, ← `(.refuted sourceFailingAt% failingOn%))
        | some (.clause ..) => pure (← `(.broken clauseAt% clausePlace% clauseOn%),
            ← `(.broken sourceClauseAt% clausePlace% clauseOn%))
        | _ => pure (← `(.violation (mapTrace% "map.json") (mapFailure% "map.json")),
            ← `(.violation (mapTrace% "map.json") sourceFailure%))
      `(PlacedBehaviorStatementV11.Claim $graph modelName% items% origins% copies% idle% bindings%
        sourceScope% sourceSlots% sourceListing% sourceStandings% sourceLists%
        (PlacedBehaviorStatementV11.pendingOf normalOf% modelName% $out) $at_)
    | .behavior => do
      let out ← match failure with
        | none => pure kept
        | some (.property _) => pure out
        | some (.clause ..) => `(.broken clauseAt% clausePlace% clauseOn%)
        | _ => `(.violation (mapTrace% "map.json") (mapFailure% "map.json"))
      `(BehaviorStatementV11.Claim $graph modelName% $covered slots% listing% standings% lists%
        (BehaviorStatementV11.pendingOf $graph modelName% $out) $out)
    | .compose => `(ComposeStatementV11.Claim $graph modelName% .finite idle% bindings%
        sourceScope% sourceSlots% sourceListing% sourceStandings%
        (ComposeStatementV11.pendingOf normalOf% modelName% .finite $out) $placed)
    | .imports => `(ComposeStatementV11.ImportClaim $graph modelName% .finite items% origins% copies%
        idle% bindings% sourceScope% sourceSlots% sourceListing% sourceStandings%
        (ComposeStatementV11.pendingOf normalOf% modelName% .finite $out) $placed)
    | .fairRefine => do
      let out ← match failure with
        | none => pure kept
        | some (.map _) => `(.violation (mapTrace% "map.json") (mapFailure% "map.json"))
        | _ => pure out
      `(FairRefineStatementV11.Claim $graph modelName% $covered slots%
        listing% standings% fairs% (FairRefineStatementV11.pendingOf $graph modelName% $out) answers%
        $out)
    | .temporal => do
      let out ← if failure.isNone then `(.holds holding%) else pure out
      `(TemporalStatementV11.Claim $graph modelName% $covered slots% listing%
        standings% (TemporalStatementV11.pendingOf $graph modelName% $out) answers% $out)
    | .past => do
      let out ← if failure.isNone then `(.holds holding% recalled%) else `(.refuted missedAt% missedOn%)
      `(PastStatementV11.Claim $graph modelName% $covered slots% listing%
        standings% (PastStatementV11.pendingOf $graph modelName% $out) answers% timed% $out)
    | .branch => do
      let out ← if failure.isNone then `(.holds holding% recalled% forkHolding%) else `(.refuted forkFailing% forkShown%)
      `(BranchStatementV11.Claim $graph modelName% $covered slots% listing%
        standings% (BranchStatementV11.pendingOf $graph modelName% $out) answers% timed% forked% $out)
    | .prob => do
      let out ← if failure.isNone then `(.holds chanceHolding%) else `(.refuted chanceFailing% chanceStart%)
      `(ProbStatementV11.Claim $graph modelName% $covered slots% listing%
        standings% (ProbStatementV11.pendingOf $graph modelName% $out) answers% timed% forked% chancePlaces%
        $out)
    | .confined => do
      let out ← match ← Report.evidence with
        | .exit => `(.broken exitAt% exitOn%)
        | .round => `(.refuted roundAt% roundOn%)
        | _ => `(.holds boundsKept%)
      `(ConfinedStatementV11.Claim $graph modelName% $covered slots% listing%
        standings% (ConfinedStatementV11.pendingOf $graph modelName% $out) answers% bounds% $out)
    | .refine => `(RefineStatementV11.Claim $graph modelName% .finite $covered slots% listing%
        standings% (RefineStatementV11.pendingOf $graph modelName% .finite $out) $out)
    | .step => `(StepStatementV11.Claim $graph modelName% $covered slots% listing%
        (SourceStatementV11.pendingOf $graph modelName%) $out)
    | .source => `(SourceStatementV11.Claim $graph modelName% $covered slots%
        (SourceStatementV11.pendingOf $graph modelName%) $out)
  -- A setting that was dropped unjudged is part of the claim, with the reason for it.
  let stx ← if (← Report.omissions).isEmpty then pure stx else do
    let scope ← if (← Report.composed).isSome then `(sourceScope%) else pure covered
    `(OmissionStatementV11.Claim $graph modelName% omissions% $scope $stx)
  Term.elabTerm stx (some (.sort .zero))

macro "claim%" : term => `(claimFor% (inputGraph% "graph.json") scope%)

/-- The theorem of a job, inside the claim that names each unjudged setting. -/
elab "released% " job:ident : term <= expected => do
  let stx ← match ← Report.form with
    | .composed none _ =>
      `(OmissionStatementV11.claim (.composed (n := normalOf%) kernel_rfl%) kernel_rfl% $job)
    | .composed (some _) _ =>
      `(OmissionStatementV11.claim (.imported (f := flatOf%) (n := normalOf%) kernel_rfl% kernel_rfl%) kernel_rfl% $job)
    | _ => `(OmissionStatementV11.claim .source kernel_rfl% $job)
  Term.elabTerm stx (some expected)

/-- The theorem is about the statement that the dispatch picks, and says so by name. -/
def stated (root : Name) (s : Report.Statement) : Inspect Unit := do
  let some (.thmInfo proof) := (← getEnv).find? root | throwError "expected theorem {root}"
  unless proof.type.getAppFn.constName? == some s.claim do throwError "swapped statement"

/-- With a setting that is dropped unjudged, `around` is the claim that names it, about that statement and around the
    audited theorem. Without one there is no such claim. It is of this file, so the walk of its closure starts at the
    compiled theorem that makes it, which reaches everything that reads the setting. -/
def wrapped (root : Name) (s : Report.Statement) (around : Option Name) : Inspect Unit := do
  unless around.isSome == !(← Report.omissions).isEmpty do throwError "unnamed omission"
  let some name := around | return
  let some (.thmInfo claim) := (← getEnv).find? name | throwError "expected theorem {name}"
  unless claim.type.getAppFn.constName? == some ``OmissionStatementV11.Claim &&
      claim.type.getAppArgs.back?.bind (·.getAppFn.constName?) == some s.claim &&
      claim.value.getUsedConstants.contains root do throwError "swapped statement"
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  audit ``OmissionStatementV11.claim [``OmissionStatementV11.unjudged, ``F0.V11.testExpectation] []

/-- What a claim about the assumptions goes through: the reading without states, and what each entry means. -/
def assumeNeeds : F0.V11.AssumeOutcome → List Name
  | .assumptionsChecked => [``F0.V11.checkedU]
  | .assumptionFalse _ => [``F0.V11.failsU]
  | .assumptionFault _ => [``F0.V11.faultsU]

/-- Whatever is about states. No claim about assumptions has any of it under it. -/
def stateful : List Name := [``F0.V11.readC, ``F0.V11.Context, ``F0.V11.SafeC, ``F0.V11.ViolationC,
  ``SourceDraft.Scope.Full, ``SourceStatementV11.claim, ``StepStatementV11.claim, ``RefineStatementV11.claim,
  ``LanguageStatementV11.Claim, ``TemporalStatementV11.claim, ``PastStatementV11.claim, ``BranchStatementV11.claim,
  ``ProbStatementV11.claim, ``ConfinedStatementV11.claim, ``ComposeStatementV11.claim, ``FairRefineStatementV11.claim,
  ``BehaviorStatementV11.claim, ``PlacedBehaviorStatementV11.claim, ``OrbitStatementV11.claim, ``RankingStatementV11.claim]

/-- The same for a model without states. It has no certificate of states. -/
def releaseAssumptions (root : Name) : Inspect Unit := do
  for name in ["cert.json", "edge.json", "map.json", "lasso.json", "temporal.json", "miss.json", "past.json",
      "branch.json", "odds.json", "exit.json", "round.json", "confined.json", "clause.json", "fair.json", "orbit.json", "sym.json",
      "rank.json"] do
    if ← System.FilePath.pathExists name then throwError "states of a model without any"
  let out ← Report.assumeOutcome
  let actual := (toJson (← Report.assumePacket out)).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  stated root .assumptions
  audit root (roots .assumptions ++ assumeNeeds out) stateful
  IO.FS.writeFile "audited.json" actual

/-- Rebuild the packet from the inputs and the evidence. A file that says
    anything else is refused. -/
def release (root : Name) (around : Option Name := none) : Inspect Unit := do
  if (← Report.form) matches .assumptions _ then
    if around.isSome then throwError "unnamed omission"
    return ← releaseAssumptions root
  if ← System.FilePath.pathExists "assume.json" then throwError "assumptions of a model with states"
  let handlers ← Report.handlers
  let generics ← Report.generics
  let model ← Report.model
  let (plan,filters) ← Report.plan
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
  let recalling ← Report.recalling
  let past ← recalling.mapM fun r => do
    let named ← match r.out with
      | .refuted _ l => some <$> IO.ofExcept (F0.V11.lassoReport (← Report.input) model l)
      | _ => pure none
    Report.past r named
  let forking ← Report.forking
  let branching ← forking.mapM fun f => do
    let named ← match f.out with
      | .refuted _ e => some <$> IO.ofExcept (F0.V11.failingReport (← Report.input) model e)
      | _ => pure none
    Report.branching f named
  let chancing ← Report.chancing
  let chances ← chancing.mapM fun c => do
    let named ← match c.out with
      | .refuted _ v => some <$> IO.ofExcept (F0.V11.failingReport (← Report.input) model (.start v))
      | _ => pure none
    Report.chances c named
  let confining ← Report.confining
  let confined ← confining.mapM fun r => do
    Report.confinement r (← IO.ofExcept (Report.shownBy (F0.V11.lassoReport (← Report.input) model) r.out))
  let fairly ← Report.fairly
  let fair ← fairly.mapM fun f => do
    let named ← match f.out with
      | .refuted _ _ l => some <$> IO.ofExcept (F0.V11.lassoReport (← Report.input) model l)
      | _ => pure none
    Report.fair f (asked.getD []) named
  let behaving ← Report.behaving
  let behavior ← behaving.mapM fun b => do
    let named ← match b.out with
      | .refuted _ l | .broken _ _ l => some <$> IO.ofExcept (F0.V11.lassoReport (← Report.input) model l)
      | _ => pure none
    Report.behavior b (asked.getD []) named
  let ranking ← Report.ranking
  let statement ← Report.statement
  -- A claim that has the requests is about the steps as well, whether or not the model has properties.
  let stepped := steps.isSome || asked.isSome
  -- By induction the properties are a load of their own, which a model without any does not have.
  let judging := if evidence matches .symbolic then steps.isSome else stepped
  let strategy ← match evidence with
    | .symbolic => do
      unless Report.eligible plan filters && (← Report.composed).isNone do
        throwError "no certificate, and no symbolic proof for such a source"
      pure "symbolic"
    | _ => pure "replay"
  let decided := (fairly.map (·.out)).or (behaving.map (·.out.below))
  -- A property of branching time or about chances fails in a safe model, so the evidence is a closure as for one that holds.
  let failed := failure.isSome && forking.isNone && chancing.isNone
  let route := Report.route evidence scope stepped failed states decided.isSome
  let keys ← System.FilePath.pathExists "key.json"
  if keys then
    unless (evidence matches .symbolic) && ((statement matches .source) || (statement matches .step)) &&
        filters.isEmpty && scope.omitted.isEmpty do
      throwError "key proof for wrong statement"
    KeyEvidence.check steps.isSome
  let needs := if keys then KeyEvidence.dependencies steps.isSome else
    if (evidence matches .symbolic) && recalling.isSome then historyNeeds else
    if let some b := behaving then behaviorNeeds b.out else
    if let some f := fairly then fairNeeds f.out ++ (judged.map (judgedNeeds ·.out)).getD [] else
    needs judging (!filters.isEmpty) failed route ++
    (if asked.isSome && !failed then mapNeeds route else []) ++
    (match evidence, asked, steps with
      | .symbolic, none, _ => if ranking.isSome then [``F0.V11.Sym.live] else [``F0.V11.Sym.safe]
      | .symbolic, some _, none => [``F0.V11.Sym.safeR]
      | .symbolic, some _, some _ => [``F0.V11.Sym.safeSR]
      | _, _, _ => []) ++ (judged.map (judgedNeeds ·.out)).getD [] ++ (recalling.map (recallingNeeds ·.out)).getD [] ++
      (forking.map (forkingNeeds ·.out)).getD [] ++ (chancing.map (chancingNeeds ·.out)).getD [] ++ (confining.map (confiningNeeds ·.out)).getD []
  let packet ← Report.sourced
    { receipt := ← Report.receipt statement, model, semantics := "v1.1", strategy, scope, handlers, generics, steps,
      refinements := Report.refinements asked (if failed then failure else none) decided, temporal, past, branching, chances,
      confined, fair, imports := ← Report.imports, behavior,
      symmetry := ← Report.symmetry, ranking, failure, states }
  packet.fits statement
  let actual := (toJson packet).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  stated root statement
  wrapped root statement around
  if packet.inductive_.isSome then
    let some (.thmInfo info) := (← getEnv).find? `Job.checkedInductive | throwError "no inductive claim"
    unless info.type.getAppFn.constName? == some ``InductiveStatementV11.Claim &&
        info.value.getUsedConstants.contains (around.getD root) do throwError "swapped inductive claim"
    for ax in ← collectAxioms `Job.checkedInductive do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
    audit ``InductiveStatementV11.claim [``InductiveStatementV11.expand, ``InductiveStatementV11.remaining] []
  if packet.trace.isSome then
    let some (.thmInfo info) := (← getEnv).find? `Job.hidden | throwError "no hidden roles"
    let expected := if around.isSome then ``OmissionStatementV11.Claim else statement.claim
    unless info.type.getAppFn.constName? == some ``HiddenStatementV11.Claim &&
        info.type.getAppArgs.back?.bind (·.getAppFn.constName?) == some expected &&
        info.value.getUsedConstants.contains (around.getD root) do throwError "swapped hidden claim"
    for ax in ← collectAxioms `Job.hidden do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
    audit ``HiddenStatementV11.claim [``HiddenStatementV11.listing, ``HiddenStatementV11.remaining] []
  if packet.continuation.isSome then
    let some (.thmInfo info) := (← getEnv).find? `Job.closedFairly | throwError "no fair continuation"
    let expected := if around.isSome then ``OmissionStatementV11.Claim else statement.claim
    unless info.type.getAppFn.constName? == some ``ContinuationStatementV11.Claim &&
        info.type.getAppArgs.back?.bind (·.getAppFn.constName?) == some expected &&
        info.value.getUsedConstants.contains (around.getD root) &&
        info.value.getUsedConstants.contains `Job.continues do throwError "swapped continuation claim"
    for ax in ← collectAxioms `Job.closedFairly do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
    audit ``ContinuationStatementV11.claim
      [``ContinuationStatementV11.read, ``ContinuationStatementV11.remaining] []
    audit `Job.continues [``F0.V11.Fairness.answered_iff, ``F0.V11.goes_on_sound] []
  audit root (roots statement ++ [``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ needs)
    (match evidence with | .symbolic => closures | _ => [])
  IO.FS.writeFile "audited.json" actual

/-- Rebind the theorem of a job to a second read of the inputs and the evidence, and audit it. With an unjudged
    setting what is bound is the claim that names it, around the theorem of the job. -/
elab "rebind% " job:ident : command => do
  let inner ← if (← Report.omissions).isEmpty then do
    Command.elabCommand (← `(command| example : claim% := $job))
    pure job
  else do
    let name := mkIdent `Job.released
    Command.elabCommand (← `(command| theorem $name:ident : claim% := released% $job))
    pure name
  if (← Report.expanded).isSome then
    let checked := mkIdent `Job.checkedInductive
    Command.elabCommand (← `(command|
      theorem $checked:ident : InductiveStatementV11.Claim (inputGraph% "original.json") modelName%
          inductiveListing% sourceScope% (fun g s => claimFor% g s) :=
        InductiveStatementV11.claim (read := inputGraph% "graph.json") (inner := scope%)
          kernel_rfl% kernel_rfl% $inner))
  else
    unless (← Report.form) matches .assumptions _ do
      if (← Report.hiddenRoles (← Report.claimed)).isSome then
        let name := mkIdent `Job.hidden
        Command.elabCommand (← `(command|
          theorem $name:ident : HiddenStatementV11.Claim (inputGraph% "graph.json") modelName%
              hiddenRoles% sourceScope% scope% claim% :=
            HiddenStatementV11.claim kernel_rfl% kernel_rfl% $inner))
      else if (← Report.continuation (← Report.claimed)).isSome then
        let name := mkIdent `Job.closedFairly
        let proof := mkIdent `Job.continues
        let context := mkIdent `Job.continuing
        Command.elabCommand (← `(command|
          theorem $name:ident : ContinuationStatementV11.Claim (inputGraph% "graph.json") modelName%
              fairInstances% sourceScope% scope% claim% :=
            ContinuationStatementV11.claim (c := $context) kernel_rfl% kernel_rfl% $proof $inner))
  release job.getId (if inner.getId == job.getId then none else some inner.getId)

end Release

namespace Release
open Lean Elab F0.V11 RankingStatementV11.Eventually Report.Projected

/-- Rebind the compiled theorem to a fresh reading, including the actual failed edge. -/
elab "confirmRank% " root:ident : command => do
  let (rs, r) ← Report.projectedRank
  let data ← `((eventualRank% : Rankings × Ranked))
  let some (.thmInfo info) := (← getEnv).find? root.getId | throwError "missing rank proof"
  let claim := info.type.getAppFn.constName?.getD .anonymous
  let required ← if claim == ``Failed then do
    Command.elabCommand (← `(command|
      example : Failed (inputGraph% "graph.json") modelName% scope% slots%
          (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) ($data).1 ($data).2 contextOf%
          (rankPath% : Path).before (rankPath% : Path).after := $root))
    pure [``checkEdge_sound, ``path_within, ``legal_sound]
  else do
    unless claim == ``Certified do throwError "swapped rank proof"
    Command.elabCommand (← `(command|
      example : Certified (inputGraph% "graph.json") modelName% scope% slots%
          (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) ($data).1 ($data).2 contextOf% := $root))
    pure [``certify, ``owes, ``of_leads, ``Ranked.Owes.closed, ``Ranked.Owes.agrees]
  audit root.getId (`Job.verified :: ``RankingStatementV11.Eventually.read :: required) []
  IO.FS.writeFile "projected.json" (← Report.projectedReceipt rs r.source claim).compress

end Release

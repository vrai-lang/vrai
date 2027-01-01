import DutyJoin
import DutyFeed
import BranchMany
import MarkFeed
import CheckFamilyBytes
import FairViolation
import NativeFairSearch

/-! The only external input is the size-limited source request. No constructor
of Tree, Marks or FairProof is decoded from the caller. Search has no authority
to publish. v6 uses DutyJoin's bounded decoder. v8 and v9 keep typed evidence
in process and meter all tables before invoking their respective checkers. -/
namespace F0.V11.Compiled
namespace DutyJoin
-- The v6 writer from DutyJoinControls, shared with the in-process size checks.
namespace Write
structure Buffer where
  bytes : ByteArray
  limits : Limits
  left : Nat

abbrev Put := StateT Buffer (Except Reason)

private def emit (b : UInt8) : Put Unit := do
  let out ← get
  if out.bytes.size ≥ cap out.limits then throw (.exhausted "proposal bytes")
  if out.left == 0 then throw (.exhausted "allocation")
  set { out with bytes := out.bytes.push b, left := out.left - 1 }

private def number : Nat → Nat → Put Unit
  | 0, _ => throw (.exhausted "integer width")
  | fuel + 1, n => do
    if n < 128 then emit n.toUInt8
    else
      emit (128 + n % 128).toUInt8
      number fuel (n / 128)

private def nat := number Temporal.maxDigits

-- Match Read.vector and Temporal.vectorOf exactly. Header labels instead
-- compare in place against the plan, with no newly decoded list.
private def entries {α : Type} (limit : Nat) (one : α → Put Unit) (xs : List α) : Put Unit := do
  let n := xs.length
  if n > limit then throw (.exhausted "entries")
  nat n
  let out ← get
  if 2 * n > out.left then throw (.exhausted "allocation")
  set { out with left := out.left - 2 * n }
  for x in xs do one x

private def vector {α : Type} (one : α → Put Unit) (xs : List α) : Put Unit :=
  entries Temporal.maxLength one xs

private def text (s : String) : Put Unit := do
  nat s.utf8ByteSize
  let out ← get
  if s.utf8ByteSize > cap out.limits - out.bytes.size then throw (.exhausted "proposal bytes")
  if s.utf8ByteSize > out.left then throw (.exhausted "allocation")
  set { out with bytes := out.bytes ++ s.toUTF8, left := out.left - s.utf8ByteSize }

private def value : Nat → V → Put Unit
  | 0, _ => throw (.exhausted "value depth")
  | depth + 1, v => do
    match v with
    | .bool b => emit (if b then 1 else 0)
    | .int (.ofNat n) => emit 2; nat n
    | .int (.negSucc n) => emit 3; nat n
    | .con k vs => emit 4; nat k; vector (value depth) vs
    | .list vs => emit 5; vector (value depth) vs

private def state := value Temporal.maxDepth

private def tree : Nat → Tree → Put Unit
  | 0, _ => throw (.exhausted "tree depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .node l v r => do emit 1; tree d l; state v; tree d r

private def table {α : Type} (one : α → Put Unit) : Nat → Map α → Put Unit
  | 0, _ => throw (.exhausted "map depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .node l v a r => do emit 1; table one d l; state v; one a; table one d r

private def way : Way → Put Unit
  | .loop l => do
    let lim := (← get).limits
    let n := states lim
    if l.stem.length + l.tail.length + 1 > steps lim then throw (.exhausted "steps")
    if n == 0 then throw (.exhausted "entries")
    emit 0
    entries (n - 1) state l.stem
    state l.head
    entries (n - 1 - l.stem.length) state l.tail
  | .step n v => do emit 1; nat n; state v

private def row (x : List Bool × Nat) : Put Unit := do
  vector (fun b => emit (if b then 1 else 0)) x.1
  nat x.2

private def arc (a : Arc) : Put Unit := do
  nat a.src
  nat a.dst
  vector nat a.marks

private def emptyCert : Nat → F0.V11.Empty → Put Unit
  | 0, _ => throw (.exhausted "empty depth")
  | _ + 1, .done => emit 0
  | _ + 1, .often i => do emit 1; nat i
  | d + 1, .strong i t rest => do emit 2; nat i; nat t; emptyCert d rest
  | d + 1, .split n l r => do emit 3; nat n; emptyCert d l; emptyCert d r

private def product (p : Proof) : Put Unit := do
  table way Temporal.maxDepth p.ways
  table (vector row) Temporal.maxDepth p.nodes
  entries (min 2000000 (cap (← get).limits)) arc p.arcs
  emptyCert Temporal.maxDepth p.empty

private def frame (r : RequestBytes) (e : StepBehavior.Evidence) : Put Unit := do
  emit 6
  text r.model
  text r.requestId
  match e.steps with
  | none => emit 0
  | some s =>
    emit 1
    nat s.position
    nat s.names.length
    for name in s.names, i in [:s.names.length] do
      nat i
      text name
  nat e.products.length
  for (k, _) in e.products do
    nat k.position
    nat k.index
  tree Temporal.maxDepth e.states
  for (_, ps) in e.products do
    let .parts parts := ps | throw (.unsupported "whole")
    nat parts.length
    for p in parts do product p

def encode (r : RequestBytes) (e : StepBehavior.Evidence) : Except Reason ByteArray := do
  let (_, out) ← (frame r e).run ⟨ByteArray.empty, r.limits, 3 * cap r.limits⟩
  return out.bytes

private def mark : Nat → Marks → Put Unit
  | 0, _ => throw (.exhausted "marks depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .two x y => do emit 1; mark d x; mark d y
  | d + 1, .ranked t x => do emit 2; table nat Temporal.maxDepth t; mark d x

private def atSlot (k : Occurrence) : Put Unit := do
  nat k.position
  nat k.index

def branch (e : BranchMany.Evidence) : Put Unit := do
  tree Temporal.maxDepth e.tree
  entries 32 (fun (k, x) => do atSlot k; mark Temporal.maxDepth x) e.marks

private def station (s : Station) : Put Unit := do
  entries 32 nat s.nums
  state s.image
  vector state s.next
  entries 32 (vector state) s.taken

private def instances (xs : List Instance) : Put Unit :=
  entries 32 (fun i => do
    atSlot i.at_
    emit (if i.strong then 1 else 0)
    vector text i.names
    vector state i.values) xs

private def fairHeader (b : RefinementBinding) (source target : List Instance) : Put Unit := do
  atSlot b.slot
  vector text b.specPath
  vector text b.mapPath
  for path in [b.specFile, b.mapFile, b.initFile, b.nextFile] do
    text path
  instances source
  instances target

def counterexample (e : FairViolation.Evidence) : Put Unit := do
  fairHeader e.binding e.source e.target
  nat e.clause
  instances [e.broken]
  way (.loop e.path)

def fair (e : FairMap.Evidence) : Put Unit := do
  fairHeader e.binding e.source e.target
  tree Temporal.maxDepth e.states
  table way Temporal.maxDepth e.fair.ways
  table station Temporal.maxDepth e.fair.stations
  table (entries 32 (vector state)) Temporal.maxDepth e.fair.images
  entries 32 (fun (arcs, cert) => do
    entries 2000000 arc arcs
    emptyCert Temporal.maxDepth cert) e.fair.graphs
  entries 32 (fun (k, p) => do atSlot k; product p) e.properties

def fits (l : Limits) (put : Put Unit) : Except Reason Unit :=
  put.run' ⟨ByteArray.empty, l, 3 * cap l⟩
end Write

private def stop : DutyFeed.Stop → Reason
  | .scope why => .unsupported (diagnostic why)
  | .rejected why => .invalid (diagnostic why)
  | .exhausted _ "states" => .exhausted "states"
  | .exhausted _ "steps" => .exhausted "steps"
  | .exhausted _ _ => .exhausted "feed"
  | .reach .deadlock => .unsupported "deadlock"
  | .reach _ => .unsupported "reach"
  | .violationNeedsRoute duty =>
    if duty.startsWith "step_properties[" then .unsupported "step violation"
    else if duty.startsWith "invariants[" then .unsupported "state violation"
    else .unsupported "temporal violation"
  | .product _ _ => .unsupported "product"

def propose (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  if r.schemaVersion != 6 then throw (.unsupported "version")
  unless matchesGraph r g do throw (.invalid "graph identity")
  if milliseconds r.limits == 0 then throw (.exhausted "timeout")
  let _ ← select g r.model
  let base : DutyFeed.Limits := {}
  let l := r.limits
  let b := { base.budget with bytes := cap l, units := cap l }
  let p ← (DutyFeed.propose ⟨states l, steps l, b⟩ g r.model).mapError stop
  Write.encode r p.evidence

end DutyJoin
namespace Joint

inductive Finding where
  | holds
  | refuted (e : FairViolation.Evidence) (omitted : List SourceDraft.Setting)

structure Decision where
  finding : Finding := .holds
  statement : String
  keys : List Occurrence
  steps : Option Listing
  deadlock : Bool
  terminal : Bool
  reported : Nat
  source : List Instance := []
  views : List Occurrence := []
  target : List Instance := []
  maps : List RefinementBinding := []

private def duty (r : RequestBytes) (g : Surface.Graph) : Except Reason Decision := do
  let bytes ← DutyJoin.propose r g
  let o ← DutyJoin.checkDutyBytes r g bytes
  return {
    statement := "BehaviorStatementV11.Claim", keys := o.duties.keys,
    steps := o.duties.steps, deadlock := o.state.deadlock, terminal := o.state.terminal,
    reported := o.evidence.states.count, source := o.duties.lists.model, views := o.duties.lists.views }

private def reachLimits (l : Limits) : ReachLimits :=
  ⟨min 4096 l.maxStates, 4096, min 4096 l.maxStates, min 100000 l.maxSteps,
    DutyJoin.cap l, min 10000000 l.budget⟩

private def reachError : ReachStop → Reason
  | .states | .starts => .exhausted "states"
  | .steps => .exhausted "steps"
  | .bytes | .depth | .fuel | .fanout => .exhausted "reach"
  | .deadlock => .unsupported "closure"
  | .filters => .unsupported "filters"
  | _ => .unsupported "reach"

private def branch (r : RequestBytes) (g : Surface.Graph) : Except Reason Decision := do
  let .ok c := readW g r.model | throw (.unsupported "branch reader")
  let d := BranchMany.duties c
  let old := c.older.older
  let base := old.refined
  if !base.steps.context.constraints.isEmpty then throw (.unsupported "filters")
  if d.asked.isEmpty then throw (.unsupported "no properties")
  if d.steps.any (·.names.isEmpty) then throw (.unsupported "empty steps")
  if d.keys ≠ d.asked.map Prod.fst then throw (.unsupported "mixed properties")
  if d.keys.length < 2 && d.steps.isNone then throw (.unsupported "single property")
  if d.keys.length > 32 then throw (.exhausted "properties")
  if !d.requests.isEmpty then throw (.unsupported "refinement")
  unless BranchStatementV11.describes g r.model .Full [] d.steps [] d.asked [] d.keys
      c.base.scope (.holds [] [] d.keys) do throw (.unsupported "omitted")
  let lim := reachLimits r.limits
  let .closed t vs _ ← (BoundedReach.explore base lim).mapError reachError
    | throw (.unsupported "closure")
  let mut marks := []
  let budget : MarkFeed.Budget := ⟨lim.states + 1, lim.steps + 1, 64, lim.fuel / d.keys.length⟩
  for j in c.judged do
    unless t.every j.answered do throw (.unsupported "predicate")
    -- Rank one formula on the already explored states. Only this producer
    -- sees a singleton. The original graph and every edge go to check.
    let step := { base.steps with properties := [] }
    let inner := { old with
      refined := { base with steps := step },
      standings := old.standings.filter (fun x => decide (x.1 = j.at_)) }
    let one := { c with judged := [j], older := { c.older with older := inner } }
    let (_, x, failed) ← (MarkFeed.supply budget one (t, vs)).mapError (fun
      | .exhausted why => Reason.exhausted why
      | .timeout => .exhausted "evaluation"
      | _ => .unsupported "marks")
    if failed.isSome then throw (.unsupported "not all starts")
    marks := (j.at_, x) :: marks
  let e : BranchMany.Evidence := ⟨t, marks.reverse⟩
  DutyJoin.Write.fits r.limits (DutyJoin.Write.branch e)
  let result ← (BranchMany.check g r.model (min 100000 r.limits.budget) e).mapError (fun
    | .limit => Reason.exhausted "marks"
    | _ => .invalid "branch evidence")
  return {
    statement := "BranchStatementV11.Claim", keys := result.keys, steps := result.steps,
    deadlock := c.base.deadlock, terminal := c.base.terminal.isSome, reported := vs.length }

private def fairReason : FairMap.Reason → Reason
  | .limit => .exhausted "fair map"
  | .vacant => .unsupported "vacant"
  | .multiple => .unsupported "multiple maps"
  | .steps => .unsupported "step properties"
  | .filters => .unsupported "filters"
  | .scope | .pending => .unsupported "omitted"
  | .reader | .noFairRequest | .unsupported => .unsupported "fair map"
  | _ => .invalid "fair evidence"

private def fair (r : RequestBytes) (g : Surface.Graph) : Except Reason Decision := do
  let plan ← (NativeFair.read g r.model).mapError fairReason
  let c := plan.context
  let t := plan.time
  if let some why := FairMap.shape c t then throw (fairReason why)
  let [f] := c.judged | throw (.unsupported "fair request")
  -- Both proposals need closed concrete reachability. The positive checker
  -- verifies the entire map. A refutation verifies the mapped lasso only.
  let lim := reachLimits r.limits
  let .closed tree vs _ ← (BoundedReach.explore { c.base with standings := [], refined := [] } lim).mapError reachError
    | throw (.unsupported "closure")
  match NativeSearch.judgeF c vs f with
    | some (.refuted i path) =>
      let some goal := f.goals.instances[i]? | throw (.invalid "fair clause")
      let e : FairViolation.Evidence := ⟨plan.binding, c.model.instances, f.goals.instances, i, goal, path⟩
      DutyJoin.Write.fits r.limits (DutyJoin.Write.counterexample e)
      (FairViolation.check plan e).mapError fairReason
      return {
        finding := .refuted e (FairViolation.omitted t.standings e)
        statement := "FairRefineStatementV11.Claim", keys := t.standings.map Prod.fst, steps := none
        deadlock := c.program.deadlock, terminal := c.program.terminal.isSome, reported := vs.length
        source := e.source, target := e.target, maps := [e.binding] }
    | some (.holds proof) =>
      let mut ps := []
      for j in t.judged do
        let some p := NativeSearch.judge t vs proof.ways j | throw (.unsupported "no temporal proof")
        ps := (j.at_, p) :: ps
      let e : FairMap.Evidence := ⟨plan.binding, c.model.instances, f.goals.instances, tree, proof, ps.reverse⟩
      DutyJoin.Write.fits r.limits (DutyJoin.Write.fair e)
      (NativeFair.check plan e).mapError fairReason
      return {
        statement := "FairRefineStatementV11.Claim", keys := FairMap.keys e, steps := none,
        deadlock := c.program.deadlock, terminal := c.program.terminal.isSome, reported := vs.length,
        source := e.source, target := e.target, maps := [e.binding] }
    | none => throw (.unsupported "no fair proof")

structure CheckedResponse where
  decision : Decision
  properties : List String
  assumptions : List (Nat × Nat)
  invariants : List (Nat × Nat)

def runChecked (r : RequestBytes) (g : Surface.Graph) : Except Reason CheckedResponse := do
  unless matchesGraph r g do throw (.invalid "joint graph")
  if r.limits.timeoutMs == 0 || r.limits.timeoutMs > 30000 then throw (.exhausted "timeout")
  if r.limits.budget > 67108864 then throw (.exhausted "budget")
  let .ok (_, _, _, es) := canonical g r.model | throw (.unsupported "model")
  if es.any isFilter then throw (.unsupported "filters")
  for key in ["fairness", "step_properties", "properties"] do
    if let some (_, x, _) := SourceSem.settingAt es key then
      if (listOf x).isEmpty then throw (.unsupported ("empty " ++ key))
  let places := fun key => (es.zipIdx.map Family.labelOf).find? (·.key == key)
  let positions := fun key => match places key with
    | none => []
    | some l => (List.range l.methods.length).map fun i => (l.position, i)
  let decision ← match r.schemaVersion with
    | 6 => duty r g
    | 8 => branch r g
    | 9 => fair r g
    | _ => throw (.invalid "joint version")
  let names := (places "properties").map (·.methods) |>.getD []
  if names.length != decision.keys.length then throw (.invalid "property count")
  return ⟨decision, names, positions "assumptions", positions "invariants"⟩

-- The holds-only dispatcher must never render a checked refutation as
-- success. A renderer that handles both findings can consume runChecked.
structure Response extends CheckedResponse where
  private mk ::
  positive : decision.finding = .holds

def Response.held (o : Response) : Decision := o.decision

def run (r : RequestBytes) (g : Surface.Graph) : Except Reason Response := do
  let o ← runChecked r g
  match h : o.decision.finding with
  | .holds => return ⟨o, h⟩
  | .refuted .. => throw (.unsupported "no fair proof")

end Joint
end F0.V11.Compiled

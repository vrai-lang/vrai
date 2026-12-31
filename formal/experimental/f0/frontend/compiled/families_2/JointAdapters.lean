import JointCodec
import FamilyAdapters
import StepFeed
import ComposeFeed

/-! Untrusted adapters. Selection uses the requested source only. A refusal
ends that route. Replay repeats selection and takes only bytes as evidence. -/
namespace F0.V11.Compiled.Joint
open Surface (Graph)
open Families (Cover)

inductive Kind where
  | step | compose | duties | refine
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .step => "Step"
  | .compose => "Compose"
  | .duties => "StepBehavior"
  | .refine => "Refine"

def select (g : Graph) (m : String) : Except String Kind := do
  unless g.models.contains m do throw "model"
  if !Compose.handlerFree g || !g.files.all Specialize.plainFile then return .compose
  let (p, _) ← prepare g m
  if !p.pending.isEmpty then return .refine
  let xs := SourceDraft.omitted p
  if xs.any (·.1 == "properties") then return .duties
  if xs.any (·.1 == "step_properties") then return .step
  throw "outside joint routes"

def limits : ReachLimits :=
  { starts := 4096, fanout := 4096, states := 4096, steps := 100000,
    bytes := 4194304, fuel := 2000000 }

-- Replacement for Families.Controls.cover. Keep the same typed consumers.
def cover (c : RefineContext) : Except String Cover := do
  match ← (BoundedReach.explore c limits).mapError reprStr with
  | .closed t vs _ => return (t, vs)
  | .state .. => throw "state failure"
  | .edge .. => throw "step failure"

def priorBytes (g : Graph) (m : String) : Except String ByteArray := do
  let t ← Families.selectTarget g m
  Families.produce (← cover t.base) t

private def answered : SourceSem.Res (Option Occurrence) → Except String (Option Occurrence)
  | .ok k => .ok k
  | .fault => .error "refinement fault"
  | .gap g => .error (Search.gapText g)

-- Use the already bounded rows as adjacency lists. Trace tails are shared.
-- Inspect every start and every incoming edge, even to an old target.
private def inspect (c : RefineContext) (t : Tree) (vs : List V) (rows : List (List V)) :
    Except String RefinementEvidence := do
  unless vs.length == rows.length do throw "row count"
  let mut index : Std.TreeMap V (List V) V.cmp := ∅
  for v in vs, row in rows do index := index.insert v row
  let mut todo : Array (V × List V) := #[]
  let mut seen : Std.TreeMap V Unit V.cmp := ∅
  for v in c.steps.context.base.starts do
    if !seen.contains v then
      if let some k ← answered (c.opens v) then return .fails [v] (.start k)
      seen := seen.insert v ()
      todo := todo.push (v, [])
  for i in [:vs.length] do
    let some (v, tr) := todo[i]? | throw "disconnected cover"
    let some row := index.get? v | throw "missing row"
    let path := v :: tr
    for w in row do
      if let some k ← answered (c.moves ⟨v, w⟩) then return .fails (w :: path) (.step k)
      if !seen.contains w then
        if todo.size ≥ vs.length then throw "open cover"
        seen := seen.insert w ()
        todo := todo.push (w, path)
  return .holds t

private def refineBytes (g : Graph) (m : String) : Except String ByteArray := do
  let s ← (readS g m).mapError Search.describe
  if !s.context.constraints.isEmpty then throw "filters"
  let xs ← (placed g m .finite).mapError Search.describe
  let c := contextR s xs
  if let some why := selectionR c then throw (reprStr why)
  -- Only the concrete traversal omits the requests. Inspect and replay
  -- use all original placements in order, with the same concrete steps.
  let .closed t vs rows ← (BoundedReach.explore ⟨s, [], []⟩ limits).mapError reprStr
    | throw "concrete failure"
  encodeRefine (xs.map fun x => bindingFor x.1.request) (← inspect c t vs rows)

private def dutyBytes (g : Graph) (m : String) : Except String ByteArray := do
  let c ← (readB g m).mapError Search.describe
  let r := StepBehavior.duties c
  if !c.owes.isEmpty || c.asks.isEmpty || c.asks.length > 64 ||
      c.asks.length != c.judged.length then throw "open or excessive duties"
  let closed ← cover c.refined
  -- ProductFeed takes one temporal question and no step rules. Steps
  -- have already run on every edge. The checker re-establishes all of
  -- them on the original reading, including order and multiplicity.
  let plain : RefineContext := ⟨{ c.refined.steps with properties := [], setting := none }, [], []⟩
  let mut remaining := 64
  let mut ps := []
  for a in c.asks, j in c.judged do
    unless a.1 == j.at_ && a.2.judged do throw "unjudged occurrence"
    let one : TemporalContext := ⟨plain, c.temporal.fairness, [a], [j]⟩
    let fs := j.form.conjuncts
    if fs.length > remaining then throw "conjunct limit"
    remaining := remaining - fs.length
    let parts ← fs.mapM fun f => do
      let part := onePart one j f
      unless Temporal.withinLimit part j.at_ do throw "product limit"
      let .inl p ← (ProductFeed.temporal {} part closed).mapError reprStr
        | throw "positive checker requires holds"
      pure p
    ps := (j.at_, Products.parts parts) :: ps
  encodeDuties ⟨closed.1, r.steps, r.lists.model, r.lists.views, ps.reverse⟩

def produce (g : Graph) (m : String) : Except String ByteArray := do
  match ← select g m with
  | .step =>
    let (label, e) ← (feedStep g m limits).mapError reprStr
    encodeStep label e
  | .compose =>
    encodeCompose (← (ComposeFeed.propose g m ⟨1000000000, limits⟩).mapError reprStr)
  | .refine => refineBytes g m
  | .duties => dutyBytes g m

/-- Full results and a refutation omitting exactly one expectation have
different constructors. The position comes only from the replayed scope. -/
inductive JointAnswer where
  | fullHolds | fullRefuted
  | projectedRefuted (expectPosition : Nat)
  deriving DecidableEq, Repr

private def composition (r : ComposeMap.Report) : Except String JointAnswer := do
  unless r.scope.omitted.isEmpty && r.pending.isEmpty do throw "projected composition"
  match r.out with
  | .safe => return .fullHolds
  | .violation .. => return .fullRefuted
  | _ => throw "composition outcome"

def replayBytes (g : Graph) (m : String) (b : ByteArray) : Except String JointAnswer := do
  match ← select g m with
  | .step =>
    let (l, e) ← decodeStep b
    match checkStep g m limits.states l e with
    | .refused why => throw (reprStr why)
    | .accepted .Full _ .safe => return .fullHolds
    | .accepted _ _ .safe => throw "projected safe"
    | .accepted scope _ (.stepViolation ..) | .accepted scope _ (.violation ..) =>
      match scope with
      | .Full => return .fullRefuted
      | .Projected ("expect", i) [] => return .projectedRefuted i
      | .Projected .. => throw "unexpected step scope"
  | .compose =>
    let e ← decodeCompose b
    match ← (ComposeMap.checkCompose g m (limits.states + 1) e).mapError reprStr with
    | .direct r | .imported _ r => composition r
  | .duties =>
    let e ← decodeDuties b
    let _ ← (StepBehavior.check g m e).mapError reprStr
    return .fullHolds
  | .refine =>
    let (ls, e) ← decodeRefine b
    match checkRefinement g m ls ⟨limits.states, limits.steps⟩ e with
    | .refused why => throw (reprStr why)
    | .accepted _ .safe => return .fullHolds
    | .accepted _ (.refinementViolation ..) => return .fullRefuted
    | .accepted .. => throw "refinement outcome"

end F0.V11.Compiled.Joint

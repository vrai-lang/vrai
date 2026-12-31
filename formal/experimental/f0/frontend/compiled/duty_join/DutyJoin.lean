import CheckBytes
import DutyCheck
import TemporalEvidence

/-! Experimental v6, full positive behavior only. The trusted transport freezes
the request and supplies its decoded graph. Search is outside these imports. -/
namespace F0.V11.Compiled.DutyJoin

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def cap (lim : Limits) := min lim.budget 67108864
def states (lim : Limits) := min lim.maxStates 10000
def steps (lim : Limits) := min lim.maxSteps 10000

def milliseconds (lim : Limits) := min lim.timeoutMs 30000

def diagnostic : StepBehavior.Reason → String
  | .reader => "reader" | .constraints => "constraints" | .requests => "pending requests"
  | .noStarts => "no starts" | .emptySteps => "empty steps" | .noProperties => "no properties"
  | .vacant => "vacant" | .emptyFairness => "empty fairness" | .openProperty => "open property"
  | .stepSlots => "step slots" | .fairness => "fairness" | .omitted => "omitted"
  | .starts => "starts" | .closure => "closure" | .edge => "step violation"
  | .refinement => "refinement" | .missing => "missing" | .order => "order"
  | .extra => "extra" | .continuation => "continuation" | .product => "product"

/-- Source occurrences on the canonical model, before ordinary Spock
can lower an always-property into an invariant. The loader evaluates all
assumptions before init. The booleans identify the actual state policy. -/
structure StateDuties where
  assumptions : List (Nat × Nat)
  invariants : List (Nat × Nat)
  deadlock : Bool
  terminal : Bool

private def occurrences (es : List Surface.ModelEntry) (key : String) :
    Except Reason (List (Nat × Nat)) := do
  let some (pos, _, _) := SourceSem.settingAt es key | return []
  let .ok xs := listAt es key | throw (.unsupported "setting")
  return (List.range xs.length).map fun i => (pos, i)

-- Refuse singleton, filtered and pending routes before considering any proof.
def select (g : Surface.Graph) (m : String) : Except Reason (BehaviorContext × StateDuties) := do
  let .ok (_, _, _, es) := canonical g m | throw (.unsupported "model")
  if es.any isFilter then throw (.unsupported "constraints")
  if es.any (fun | .refines .. => true | _ => false) then throw (.unsupported "open refinement")
  let ctx ← (readB g m).mapError fun
    | .stop (.assumptionFalse _) => Reason.unsupported "assumption false"
    | _ => Reason.unsupported "reader"
  let d := StepBehavior.duties ctx
  if let some why := StepBehavior.slots ctx ⟨.leaf, d.steps, d.lists.model, d.lists.views, []⟩ then
    throw (.unsupported (diagnostic why))
  if d.keys.length < 2 && d.steps.isNone then throw (.unsupported "single property")
  let goal := BehaviorStatementV11.Outcome.holds d.keys []
  unless BehaviorStatementV11.describes g m .Full [] d.steps [] d.lists ctx.program.scope goal do
    throw (.unsupported "omitted")
  unless (BehaviorStatementV11.pendingOf g m goal).isEmpty do throw (.unsupported "pending requests")
  for j in ctx.judged do
    for f in j.form.conjuncts do
      let x := (onePart ctx.temporal j f).product { j with form := f }
      if x.bodies.length > 8 then throw (.exhausted "product limit")
  let asms ← occurrences es "assumptions"
  let invs ← occurrences es "invariants"
  if invs.length != ctx.program.invariants.length then throw (.unsupported "invariant count")
  return (ctx, ⟨asms, invs, ctx.program.deadlock, ctx.program.terminal.isSome⟩)

namespace Read
open Temporal (Cursor Parse maxDepth maxDigits octet value)
private def readNat := Temporal.number maxDigits

-- Compare the exact expected UTF-8 at the cursor. No attacker-selected
-- string or label list is ever allocated.
private def text (expected reason : String) (c : Cursor) : Except String Cursor := do
  let (n, c) ← readNat c
  if n != expected.utf8ByteSize then throw reason
  if n > c.bytes.size - c.pos then throw "truncated"
  if n > c.left then throw "allocation"
  let mut i := c.pos
  for b in expected.toUTF8 do
    if c.bytes.data[i]? != some b then throw reason
    i := i + 1
  return { c with pos := i, left := c.left - n }

private def tree : Nat → Nat → Cursor → Except String (Tree × Nat × Cursor)
  | 0, _, _ => .error "tree depth"
  | fuel + 1, left, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, left, c)
    if tag != 1 then throw "tree tag"
    if left == 0 then throw "states"
    let (l, rest, c) ← tree fuel (left - 1) c
    let (v, c) ← value maxDepth c
    let (r, rest, c) ← tree fuel rest c
    return (.node l v r, rest, c)

private def vector {α : Type} (limit : Nat) (one : Parse α) : Parse (List α) := fun c => do
  let (n, c) ← readNat c
  if n > limit then throw "entries"
  if n > c.bytes.size - c.pos then throw "truncated"
  if 2 * n > c.left then throw "allocation"
  Temporal.many one n { c with left := c.left - 2 * n } []

private def way (lim : Limits) : Parse Way := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let n := states lim
    if n == 0 then throw "entries"
    let (stem, c) ← vector (n - 1) (value maxDepth) c
    let (head, c) ← value maxDepth c
    let (tail, c) ← vector (n - 1 - stem.length) (value maxDepth) c
    if stem.length + tail.length + 1 > steps lim then throw "steps"
    return (.loop ⟨stem, head, tail⟩, c)
  | 1 =>
    let (n, c) ← readNat c
    let (v, c) ← value maxDepth c
    return (.step n v, c)
  | _ => throw "way tag"

-- Require one ordered bucket per state. Charge before descending, so
-- even a repeated state cannot buy another batch of product rows.
private def productMap {α : Type} (one : Parse α) :
    Nat → Nat → Option V → Cursor → Except String (Map α × Nat × Option V × Cursor)
  | 0, _, _, _ => .error "map depth"
  | d + 1, remaining, prev, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, remaining, prev, c)
    if tag != 1 then throw "map tag"
    if remaining == 0 then throw "product states"
    let (l, rest, prev, c) ← productMap one d (remaining - 1) prev c
    let (v, c) ← value maxDepth c
    if let some u := prev then
      unless V.cmp u v == .lt do throw "product order"
    let (a, c) ← one c
    let (r, rest, last, c) ← productMap one d rest (some v) c
    return (.node l v a r, rest, last, c)

-- The graph sets the number of bits. Reject excessive counts before
-- allocating the bucket, then check each vector before Product.arcs.
private def rows (width : Nat) : Parse (List (List Bool × Nat)) := fun c => do
  let (xs, c) ← vector (2 ^ width) (fun cur => do
    let (bs, cur) ← vector width Temporal.bit cur
    if bs.length != width then throw "product width"
    let (i, cur) ← readNat cur
    return ((bs, i), cur)) c
  let mut seen : Nat := 0
  for (bits, _) in xs do
    let index := bits.foldl (fun i b => 2 * i + b.toNat) 0
    if seen.testBit index then throw "duplicate row"
    seen := seen ||| (1 <<< index)
  return (xs, c)


private def part (lim : Limits) (count width : Nat) : Parse Proof := fun c => do
  if width > 8 then throw "product limit"
  let (ws, _, _, c) ← productMap (way lim) maxDepth count none c
  let (ns, _, _, c) ← productMap (rows width) maxDepth count none c
  let (es, c) ← vector (min 2000000 (cap lim)) Temporal.arc c
  let (dead, c) ← Temporal.emptyCert maxDepth c
  return (⟨ws, ns, es, dead⟩, c)

-- Every index is explicit even for identical methods at adjacent positions.
private def listing (wanted : Option Listing) (c : Cursor) : Except String Cursor := do
  let (tag, c) ← octet c
  match wanted with
  | none =>
    if tag != 0 then throw "extra steps"
    return c
  | some s =>
    if tag != 1 then throw "missing steps"
    let (p, c) ← readNat c
    if p != s.position then throw "step position"
    let (n, c) ← readNat c
    if n != s.names.length then throw "step count"
    let mut cur := c
    for name in s.names, i in [:n] do
      let (slot, next) ← readNat cur
      if slot != i then throw "step order"
      cur ← text name "step method" next
    return cur

-- The producer budgets raw returns, including intermediates. Independently
-- bound actual successor occurrences on the decoded tree, including revisits.
private def charge (p : Program) : Tree → Nat → Except String Nat
  | .leaf, n => .ok n
  | .node l v r, n => do
    let cost := (DutyCheck.raw p.look v).length
    if cost > n then throw "steps"
    let remaining ← charge p l (n - cost)
    charge p r remaining

-- The graph supplies the counts, widths, all fairness and view data.
-- No list is sized by an unchecked count in the proposal.
def decode (r : RequestBytes) (ctx : BehaviorContext) (b : ByteArray) :
    Except String StepBehavior.Evidence := do
  let lim := r.limits
  if b.size > cap lim then throw "proposal bytes"
  let (v, c) ← octet ⟨b, 0, 3 * cap lim⟩
  if v != 6 then throw "schema"
  let c ← text r.model "model" c
  let c ← text r.requestId "request hash" c
  let d := StepBehavior.duties ctx
  let c ← listing d.steps c
  let (n, c) ← readNat c
  if n < d.keys.length then throw "missing property"
  if n > d.keys.length then throw "extra property"
  let mut cur := c
  for j in ctx.judged do
    let (p, next) ← readNat cur
    let (i, next) ← readNat next
    if p != j.at_.position || i != j.at_.index then throw "property order"
    cur := next
  let (t, rest, afterTree) ← tree maxDepth (states lim) cur
  cur := afterTree
  let mut products : Array (Occurrence × Products) := #[]
  for j in ctx.judged do
    let (k, next) ← readNat cur
    let fs := j.form.conjuncts
    if k != fs.length || k == 0 then throw "conjunct count"
    cur := next
    let mut parts : Array Proof := #[]
    for f in fs do
      let x := (onePart ctx.temporal j f).product { j with form := f }
      let (proof, next) ← part lim (states lim - rest) x.bodies.length cur
      parts := parts.push proof
      cur := next
    products := products.push (j.at_, .parts parts.toList)
  if cur.pos != b.size then throw "trailing"
  let _ ← charge ctx.program t (steps lim)
  return ⟨t, d.steps, d.lists.model, d.lists.views, products.toList⟩

def reason (s : String) : Reason :=
  if s.endsWith "depth" || ["states", "steps", "proposal bytes", "allocation", "integer width",
      "entries", "product limit", "length"].contains s then .exhausted s else .invalid s
end Read

/-- Only the graph-derived full list can be returned. No violation
constructor, reduced scope or second choice of plan. -/
structure Reply where private mk ::
  schemaVersion : Nat
  requestId : String
  model : String
  duties : StepBehavior.Result
  state : StateDuties
  evidence : StepBehavior.Evidence

def checkDutyBytes (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) : Except Reason Reply :=
  if r.schemaVersion ≠ 6 then .error (.unsupported "version")
  else if matchesGraph r g = false then .error (.invalid "graph identity")
  else if b.size > cap r.limits then .error (.exhausted "proposal bytes")
  else if milliseconds r.limits = 0 then .error (.exhausted "timeout")
  else match select g r.model with
    | .error why => .error why
    | .ok ctx => match Read.decode r ctx.1 b with
      | .error s => .error (Read.reason s)
      | .ok e => if e.states.count > states r.limits then .error (.exhausted "states") else
        match DutyCheck.check g r.model e with
        | .error why => .error (.invalid (diagnostic why))
        | .ok d => .ok ⟨6, r.requestId, r.model, d, ctx.2, e⟩

structure Result (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (o : Reply) : Prop where
  version : r.schemaVersion = 6
  binding : matchesGraph r g = true
  bytes : b.size ≤ cap r.limits
  decoded : ∃ ctx, select g r.model = .ok ctx ∧ o.state = ctx.2 ∧
    Read.decode r ctx.1 b = .ok o.evidence
  coverBound : o.evidence.states.count ≤ states r.limits
  checked : DutyCheck.check g r.model o.evidence = .ok o.duties
  schema : o.schemaVersion = 6
  request : o.requestId = r.requestId
  model : o.model = r.model
  claim : BehaviorStatementV11.Claim g r.model .Full [] o.duties.steps [] o.duties.lists []
    (.holds o.duties.keys [])

theorem checkDutyBytes_sound {spec r g b o} (faithful : FaithfulExport spec r g)
    (ok : checkDutyBytes r g b = .ok o) :
    FaithfulExport spec r g ∧ Result r g b o := by
  unfold checkDutyBytes at ok
  split at ok <;> try contradiction
  rename_i version
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i bytes
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i ctx route
  split at ok <;> try contradiction
  rename_i e decoded
  split at ok <;> try contradiction
  rename_i withinBound
  split at ok <;> try contradiction
  rename_i d checked
  cases ok
  exact ⟨faithful, Decidable.of_not_not version, by simpa using graph,
    Nat.le_of_not_gt bytes, ⟨ctx, route, rfl, decoded⟩, Nat.le_of_not_gt withinBound, checked, rfl, rfl, rfl,
    DutyCheck.check_sound checked⟩

end F0.V11.Compiled.DutyJoin

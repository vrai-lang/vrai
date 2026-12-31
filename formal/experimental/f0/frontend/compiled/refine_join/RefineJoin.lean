import CheckBytes
import Refinement
import TemporalEvidence

/-! Experimental v7, full finite refinement only. The transport owns the
ordered snapshot, digest, faithful graph export and deadline. Neither
search nor the source decoder is imported by the byte checker. -/
namespace F0.V11.Compiled.RefineJoin

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure RoutePlan where
  bindings : List RefinementBinding
  duties : List Duty

-- Use the strongest possible outcome for preflight. Even a successful
-- cover cannot discharge an omitted setting. Actual pending requests
-- (in particular on failure) are checked again by checkRefinement.
def deriveRoute (g : Surface.Graph) (m : String) : Except RefinementError RoutePlan := do
  let s ← (readS g m).mapError loadErrorR
  if !s.context.constraints.isEmpty then throw .filters
  if !s.properties.isEmpty then throw .steps
  let xs ← (placed g m .finite).mapError loadErrorR
  let c := contextR s xs
  if let some why := selectionR c then throw why
  unless RefineStatementV11.describes g m .finite .Full [] none c.standings
      s.context.base.scope .safe do throw .omitted
  return ⟨xs.map (fun x => bindingFor x.1.request), dutiesOf s.context.base⟩

def cap (lim : Limits) := min lim.budget 67108864
def states (lim : Limits) := min lim.maxStates 4096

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

private def path (xs : List String) (why : String) (c : Cursor) : Except String Cursor := do
  let (n, c) ← readNat c
  if n != xs.length then throw why
  let mut cur := c
  for x in xs do cur ← text x why cur
  return cur

private def slot : Parse Occurrence := fun c => do
  let (p, c) ← readNat c
  let (i, c) ← readNat c
  return (⟨p, i⟩, c)

private def header (r : RequestBytes) (d : RoutePlan) (c : Cursor) : Except String Cursor := do
  let c ← text r.model "model" c
  let c ← text r.requestId "request hash" c
  let (n, c) ← readNat c
  if n != d.bindings.length then throw "binding count"
  let mut cur := c
  for b in d.bindings do
    let (k, c) ← slot cur
    if k != b.slot then throw "binding order"
    let c ← path b.specPath "target" c
    let c ← path b.mapPath "mapping" c
    let c ← text b.specFile "spec file" c
    let c ← text b.mapFile "map file" c
    let c ← text b.initFile "init file" c
    cur ← text b.nextFile "next file" c
  return cur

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

-- A cover has no author-supplied adjacency. Every concrete successor
-- is recomputed, including repeated edges to already covered states.
def decode (r : RequestBytes) (d : RoutePlan) (b : ByteArray) : Except String RefinementEvidence := do
  if b.size > cap r.limits then throw "proposal bytes"
  let (v, c) ← octet ⟨b, 0, 3 * cap r.limits⟩
  if v != 7 then throw "schema"
  let c ← header r d c
  let (tag, c) ← octet c
  let (proof, c) ← match tag with
    | 0 => do
      let (t, _, c) ← tree maxDepth (states r.limits) c
      pure (RefinementEvidence.holds t, c)
    | 1 | 2 => do
      let (k, c) ← slot c
      let (n, c) ← readNat c
      if n > states r.limits then throw "states"
      if n > r.limits.maxSteps + 1 then throw "steps"
      if n > c.bytes.size - c.pos then throw "truncated"
      if 2 * n > c.left then throw "allocation"
      let (tr, c) ← Temporal.many (value maxDepth) n { c with left := c.left - 2 * n } []
      pure (RefinementEvidence.fails tr (if tag == 1 then .start k else .step k), c)
    | _ => throw "proof tag"
  if c.pos != b.size then throw "trailing"
  return proof

def reason (s : String) : Reason :=
  if s.endsWith "depth" || ["states", "steps", "proposal bytes", "allocation", "integer width",
      "length"].contains s then .exhausted s else .invalid s
end Read

def refused : RefinementError → Reason
  | .stepLimit => .exhausted "steps"
  | .stateLimit => .exhausted "states"
  | .depthLimit => .exhausted "tree depth"
  | .pending => .unsupported "pending"
  | .omitted => .unsupported "omitted"
  | why => .invalid (reprStr why)

structure Reply where private mk ::
  schemaVersion : Nat
  requestId : String
  model : String
  scope : Scope
  plan : RoutePlan
  evidence : RefinementEvidence
  requests : List (Occurrence × Standing)
  outcome : RefineStatementV11.Outcome

def limits (r : RequestBytes) : RefinementLimits :=
  ⟨states r.limits, r.limits.maxSteps⟩

def checkRefineBytes (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) : Except Reason Reply :=
  if r.schemaVersion ≠ 7 then .error (.unsupported "version")
  else if matchesGraph r g = false then .error (.invalid "graph identity")
  else if b.size > cap r.limits then .error (.exhausted "proposal bytes")
  else match deriveRoute g r.model with
    | .error why => .error (.unsupported (reprStr why))
    | .ok d => match Read.decode r d b with
      | .error why => .error (Read.reason why)
      | .ok e => match checkRefinement g r.model d.bindings (limits r) e with
        | .refused why => .error (refused why)
        | .accepted rs out => .ok ⟨7, r.requestId, r.model, .full, d, e, rs, out⟩

structure Result (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (o : Reply) : Prop where
  version : r.schemaVersion = 7
  binding : matchesGraph r g = true
  budget : b.size ≤ cap r.limits
  route : deriveRoute g r.model = .ok o.plan
  decoded : Read.decode r o.plan b = .ok o.evidence
  checked : checkRefinement g r.model o.plan.bindings (limits r) o.evidence =
    .accepted o.requests o.outcome
  schema : o.schemaVersion = 7
  request : o.requestId = r.requestId
  model : o.model = r.model
  full : o.scope = .full
  exactOutcome : o.outcome = refinementOutcome o.evidence
  ordered : ∃ xs, placed g r.model .finite = .ok xs ∧
    o.plan.bindings = xs.map (fun x => bindingFor x.1.request)
  pending : RefineStatementV11.pendingOf g r.model .finite o.outcome = []
  claim : RefineStatementV11.Claim g r.model .finite .Full [] none o.requests [] o.outcome

theorem checkRefineBytes_sound {spec r g b o} (faithful : FaithfulExport spec r g)
    (ok : checkRefineBytes r g b = .ok o) :
    FaithfulExport spec r g ∧ Result r g b o := by
  unfold checkRefineBytes at ok
  split at ok <;> try contradiction
  rename_i version
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i bytes
  split at ok <;> try contradiction
  rename_i d route
  split at ok <;> try contradiction
  rename_i e decoded
  split at ok <;> try contradiction
  rename_i rs out checked
  cases ok
  obtain ⟨claim, pending, outcome, xs, _, src, labels, _⟩ := checkRefinement_sound checked
  exact ⟨faithful, Decidable.of_not_not version, by simpa using graph, Nat.le_of_not_gt bytes,
    route, decoded, checked, rfl, rfl, rfl, rfl, outcome, ⟨xs, src, labels⟩, pending, claim⟩

theorem checkRefineBytes_exclusive {spec r g h b q a z}
    (faithful : FaithfulExport spec r g) (same : FaithfulExport spec r h)
    (ok : checkRefineBytes r g b = .ok a) (other : checkRefineBytes r h q = .ok z) :
    g = h ∧ a.plan = z.plan ∧ (a.outcome = .safe ↔ z.outcome = .safe) := by
  have eq := Option.some.inj (faithful.2.1.symm.trans same.2.1)
  subst h
  have x := (checkRefineBytes_sound faithful ok).2
  have y := (checkRefineBytes_sound faithful other).2
  refine ⟨rfl, Except.ok.inj (x.route.symm.trans y.route), ?_, ?_⟩
  · intro safe
    have claim := x.claim
    rw [safe] at claim
    exact RefineStatementV11.claim_exclusive claim y.claim
  · intro safe
    have claim := y.claim
    rw [safe] at claim
    exact RefineStatementV11.claim_exclusive claim x.claim

end F0.V11.Compiled.RefineJoin

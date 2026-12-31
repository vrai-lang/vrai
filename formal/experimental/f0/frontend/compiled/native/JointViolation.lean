import NativeJoint
import JointRefutation
import Lean.Data.Json

/-! Search is untrusted. Only a replay on the original reader can turn a
negative search indication into a single-occurrence violation. -/
namespace F0.V11.Compiled.JointViolation
open Lean (Json)

private def duty (r : RequestBytes) (g : Surface.Graph) : Except String (Checked g r.model) := do
  match h : readB g r.model with
  | .error _ => throw "linear reader"
  | .ok c =>
    have bound : BoundB g r.model c.program.scope c := ⟨h, rfl⟩
    let l := r.limits
    let slice := DutyJoin.cap l / 4
    let lim : ReachLimits := ⟨10000, 10000, DutyJoin.states l, DutyJoin.steps l, slice, 125000000⟩
    let .ok reached := BoundedReach.explore c.fair.whole lim | throw "linear reach"
    match reached with
    | .state .. => throw "state violation"
    | .edge tr i => edge c.refined.steps (boundS_of_boundR (boundR_of_boundB bound)) i tr
    | .closed t vs _ =>
      let count := c.judged.length
      if count == 0 || count > 32 then throw "property count"
      let share := (DutyJoin.cap l - slice) / count
      let budget : ProductFeed.Budget :=
        { work := 1000000 / count, bytes := min 65536 share, units := min 32768 share }
      for j in c.judged do
        -- ProductFeed selects a singleton. Keep the original steps, fairness
        -- and other duties in the context passed to the proof below.
        let step := { c.refined.steps with properties := [] }
        let one := { c with
          judged := [j], asks := c.asks.filter (fun x => decide (x.1 = j.at_)),
          refined := { c.refined with steps := step } }
        let .ok (candidate, cover) := ProductFeed.behavior budget one (t, vs) | throw "product search"
        if let .inr loop := candidate then
          if loop.states.length > min lim.states lim.steps then throw "loop size"
          return ← linear c bound j.at_ loop cover
      throw "no failing property"

private def branching (r : RequestBytes) (g : Surface.Graph) : Except String (Checked g r.model) := do
  match h : readW g r.model with
  | .error _ => throw "branch reader"
  | .ok c =>
    have bound : BoundW g r.model c.base.scope c := ⟨h, rfl⟩
    let old := c.older.older
    let base := old.refined
    let l := r.limits
    let lim : ReachLimits := ⟨min 4096 l.maxStates, 4096, min 4096 l.maxStates,
      min 100000 l.maxSteps, DutyJoin.cap l, min 10000000 l.budget⟩
    let .ok reached := BoundedReach.explore base lim | throw "branch reach"
    match reached with
    | .state .. => throw "state violation"
    | .edge tr i =>
      have br := boundR_of_boundT (boundT_of_boundP (boundP_of_boundW bound))
      edge base.steps (boundS_of_boundR br) i tr
    | .closed t vs _ =>
      let count := c.judged.length
      if count == 0 || count > 32 then throw "property count"
      let budget : MarkFeed.Budget := ⟨lim.states + 1, lim.steps + 1, 64, lim.fuel / count⟩
      for j in c.judged do
        let inner := { old with
          refined := { base with steps := { base.steps with properties := [] } },
          standings := old.standings.filter (fun x => decide (x.1 = j.at_)) }
        let one := { c with judged := [j], older := { c.older with older := inner } }
        let .ok (_, marks, failed) := MarkFeed.supply budget one (t, vs) | throw "mark search"
        if let some e := failed then
          let a ← match e with
            | .start v => pure (BranchAnswer.start v)
            | .path tr => pure (.path tr)
            | .run _ => throw "unsupported branch run"
          if branchSize t marks a > min 100000 l.budget then throw "mark size"
          let .ok () := DutyJoin.Write.fits l (DutyJoin.Write.branch ⟨t, [(j.at_, marks)]⟩)
            | throw "mark bytes"
          return ← branch c bound j.at_ t marks e
      throw "no failing branch"

private def render (r : RequestBytes) (g : Surface.Graph) (state : V → Json)
    (answer : Checked g r.model) : Except String Json := do
  let .ok (_, _, _, es) := canonical g r.model | throw "model"
  let property : Occurrence → Except String String := fun k => do
    let some l := (es.zipIdx.map Family.labelOf).find? (·.key == "properties") | throw "properties"
    if l.position != k.position then throw "property position"
    let some name := l.methods[k.index]? | throw "property index"
    pure name
  let (statement, key, k, name, kind, trace, back) ← match answer with
    | .linear k l _ => do
      pure ("BehaviorStatementV11.Claim", "properties", k, ← property k,
        "loop", l.states, Lean.toJson l.stem.length)
    | .edge rules i tr _ => do
      let some name := rules.names[i]? | throw "step index"
      pure ("StepStatementV11.Claim", "step_properties", Occurrence.mk rules.position i, name,
        "step", tr.reverse, Json.null)
    | .branch k e _ => do
      let (kind, tr) ← match e with
        | .start v => pure ("start", [v])
        | .path tr => pure ("path", tr.reverse)
        | .run _ => throw "unsupported branch run"
      pure ("BranchStatementV11.Claim", "properties", k, ← property k, kind, tr, Json.null)
  return Json.mkObj [
    ("schema_version", Lean.toJson r.schemaVersion), ("request_id", .str r.requestId),
    ("model", .str r.model), ("statement", .str statement), ("scope", .str "one_occurrence"),
    ("finding", .str "violation"), ("base_safety", .str "unproved_by_refutation"),
    ("other_requirements", .str "undecided"), ("key", .str key), ("method", .str name),
    ("position", Lean.toJson k.position), ("index", Lean.toJson k.index),
    ("kind", .str kind), ("trace", .arr (trace.map state).toArray), ("back", back)]

/-- Only negative indications from Joint.run request a witness. Exhaustion
and every other refusal stay refusals. A failed replay cannot publish. -/
def recheck (r : RequestBytes) (g : Surface.Graph) (why : Reason) :
    Except String (Checked g r.model) :=
  match r.schemaVersion, why with
  | 6, .unsupported "temporal violation" | 6, .unsupported "step violation" => duty r g
  | 8, .unsupported "not all starts" | 8, .unsupported "closure" => branching r g
  | _, _ => throw "no violation indicated"

def dispatch (r : RequestBytes) (g : Surface.Graph) (why : Reason)
    (state : V → Json) (header : Nat → ByteArray) (cap : Nat)
    (refuse : Reason → IO UInt32) : IO UInt32 := do
  let .ok checked := recheck r g why | return ← refuse why
  let .ok payload := render r g state checked | return ← refuse (.invalid "joint witness")
  let body := payload.compress.toUTF8
  if body.size > min cap r.limits.budget then return ← refuse (.exhausted "reply too large")
  let stdout ← IO.getStdout
  stdout.write (header body.size)
  stdout.write body
  stdout.flush
  return 1

end F0.V11.Compiled.JointViolation

import FilteredHolds
import ConfinedLoopSearch
import CheckFamilyBytes
import NativeLinearSearch
import ProposeFiltered
import Lean.Data.Json

/-! Single native route for properties under filters. The source request
is the only external input. Search returns typed evidence in process.
Only the existing checked results authorize a publication. -/
namespace F0.V11.Compiled.NativeFiltered
open Lean (Json)
open Surface (Graph)

-- V11RefineSearch.siftR without diagnostic traces. Test every incoming
-- edge before deduplication, including edges removed by a filter.
private abbrev Seen := Std.TreeMap V Unit V.cmp

private def sift (c : RefineContext) (prev : Option V) (seen : Seen) (ws : List V) :
    Option (List V × Seen) := do
  let mut all := seen
  let mut next : List V := []
  for w in ws do
    let .ok inside := c.steps.context.lets prev w | none
    let base := c.steps.context.base
    unless base.sound w do
      guard inside
      let .ok none := base.diagnostic w | none
      pure ()
    match prev with
    | none =>
      let .ok none := c.opens w | none
      pure ()
    | some v =>
      let .ok none := c.steps.judge ⟨v, w⟩ | none
      let .ok none := c.moves ⟨v, w⟩ | none
      pure ()
    if inside && !all.contains w then
      all := all.insert w ()
      next := w :: next
  return (next, all)

-- As in exploreR, keep only admitted successors. Debit *raw* edges
-- before filtering, including the ones that must still pass safety.
private def cover (c : ConfinedContext) (lim : Limits) : Except Reason (List V) := do
  let cap := min 8192 lim.maxStates
  if c.base.starts.length > cap then throw (.exhausted "starts")
  let some (starts, initial) := sift c.refined none ∅ c.base.starts
    | throw (.unsupported "raw starts")
  if starts.isEmpty then throw (.unsupported "no admitted start")
  let mut seen := initial
  let mut todo := starts.reverse.toArray
  let mut left := lim.maxSteps
  for i in [:cap] do
    let some v := todo[i]? | break
    let .ok (ws, none) := c.base.look v | throw (.unsupported "raw state failure")
    if ws.length > left then throw (.exhausted "steps")
    left := left - ws.length
    let some (fresh, all) := sift c.refined (some v) seen ws
      | throw (.unsupported "raw successor")
    if all.size > cap then throw (.exhausted "states")
    seen := all
    todo := todo ++ fresh.reverse.toArray
  return seen.keys

private def products (c : ConfinedContext) (space : NativeSearch.Linear.Space)
    (ways : Map Way) : Except Reason (Option FilteredHolds.Products) := do
  let mut out := []
  for j in c.judged do
    let mut parts := []
    for duty in j.duties do
      if let .live p := duty then
        let (body, seeds) := match p.plain with
          | .always inner => (inner, space.states.toList)
          | whole => (whole, c.base.starts.filter (admitted c.context none))
        let some proof ← NativeSearch.Linear.judge c.strict space ways (j.about p) body seeds
          | return none
        parts := Dead.mk proof.nodes proof.arcs proof.empty false :: parts
    out := (j.at_, parts.reverse) :: out
  return some out.reverse

private def place (k : Occurrence) : Json :=
  Json.mkObj [("position", Lean.toJson k.position), ("index", Lean.toJson k.index)]

private def scope (fs : List FilteredHolds.Label) : Json :=
  let labels := fs.map fun ((key, pos), name) =>
    Json.mkObj [("key", .str key), ("position", Lean.toJson pos), ("method", .str name)]
  Json.mkObj [("kind", .str "full_constrained"), ("filters", .arr labels.toArray)]

private def loopAnswer (g : Graph) (m : String) (base : FilteredHolds.Evidence)
    (lim : Limits) (stateJson : V → Json) : Except Reason Json := do
  -- A refutation leaves its siblings open. This route never publishes
  -- a projected answer, even when the siblings are identical.
  let [k] := FilteredHolds.keys base | throw (.unsupported "unjudged siblings")
  let e ← (ConfinedLoop.Search.propose g m).mapError fun
    | .limit => .exhausted "loop search"
    | .noLoop => .unsupported "no loop evidence"
    | _ => .unsupported "loop search"
  let result ← (ConfinedLoop.check g m e).mapError fun
    | .limit => .exhausted "loop replay"
    | _ => .invalid "loop replay"
  let s := ConfinedLoop.view result
  unless s.omitted.isEmpty && s.pending.isEmpty && s.requests.isEmpty && s.steps.isNone &&
      s.evidence.filters == base.filters && s.evidence.place == k &&
      s.confined.map Prod.fst == [k] do throw (.unsupported "open duties")
  let .loop l := s.evidence.witness | throw (.invalid "loop witness")
  if l.states.length > min lim.maxStates lim.maxSteps then throw (.exhausted "loop length")
  return Json.mkObj [("loop", Json.mkObj [("place", place k),
    ("path", .arr (l.states.map stateJson).toArray), ("back", Lean.toJson l.stem.length),
    ("base_safety", .str "unproved_by_refutation")])]

private def decideFinding (g : Graph) (m : String) (lim : Limits) (c : ConfinedContext)
    (space : NativeSearch.Linear.Space) (base : FilteredHolds.Evidence) (stateJson : V → Json) :
    Except Reason (String × Json × UInt32) := do
  let statement := "ConfinedStatementV11.Claim"
  let proposed ← if c.judged.isEmpty then pure (some base.properties) else products c space base.ways
  let some ps := proposed | do
    let failure ← loopAnswer g m base lim stateJson
    return (statement, failure, 1)
  let result ← (FilteredHolds.check g m { base with properties := ps }).mapError fun
    | .limit => .exhausted "filtered replay"
    | .condition => .unsupported "recurrence condition"
    | .scope => .unsupported "open duties"
    | .unsupported => .unsupported "property"
    | _ => .unsupported "filtered evidence"
  match FilteredHolds.decision result with
  | .temporal => return (statement, .str "holds", 0)
  | .conditional k premise =>
    let label := match premise with
      | .unknown => "unknown"
      | .impossible => "impossible"
      | .witnessed => "witnessed"
    let finding := Json.mkObj [("conditional_recurrence",
      Json.mkObj [("place", place k), ("premise", .str label)])]
    return ("RecurrenceStatementV11.Claim", finding, 0)

private def run (r : RequestBytes) (g : Graph) (dutyJson : Duty → Json)
    (instanceJson : Instance → Json) (stateJson : V → Json) : Except Reason (Json × UInt32) := do
  unless r.schemaVersion == 10 && matchesGraph r g do throw (.invalid "filtered identity")
  let lim := r.limits
  -- The loop search has a fixed 10,000-edge replay budget. Do not
  -- substitute that budget for a smaller caller-supplied policy.
  unless lim.maxStates == 10000 && lim.maxSteps == 10000 && lim.budget == 67108864 &&
      lim.timeoutMs > 0 && lim.timeoutMs ≤ 30000 do throw (.exhausted "filtered limits")
  let m := r.model
  let .ok (plan, fs) := prepare g m | throw (.unsupported "filtered source")
  if fs.isEmpty then throw (.unsupported "no filters")
  let .ok c := readQ g m | throw (.unsupported "confined reader")
  if let some why := FilteredHolds.shape c then
    match why with
    | .limit => throw (.exhausted "filtered shape")
    | _ => throw (.unsupported "filtered shape")
  let .ok qs := queries plan | throw (.unsupported "property listing")
  let keys := c.standings.map Prod.fst
  unless qs.map (·.at_) == keys do throw (.invalid "property positions")
  let vs ← cover c lim
  let tree ← FilteredSearch.cover vs.toArray (vs.length + 1) 0 vs.length
  unless FilteredHolds.fits c tree do throw (.exhausted "product")
  let some space := NativeSearch.Linear.spaceOf c.strict vs (onward c.context)
    | throw (.unsupported "filtered graph")
  let some ways := NativeSearch.Linear.waysOf c.strict space
    | throw (.unsupported "no fair continuation")
  let base := FilteredHolds.Evidence.mk (fs.map fun f => (f.setting, f.name))
    c.model.expansion.instances tree ways (keys.map fun k => (k, []))
  -- A fair loop at one start does not establish fair continuation at
  -- every reachable state. Require the same closure even on this route.
  unless (FilteredHolds.small base).isSome do throw (.exhausted "continuation size")
  unless startsC c.context tree && c.base.starts.any (admitted c.context none) &&
      tree.every (goodC c.context tree) do throw (.unsupported "filtered closure")
  unless closesQ c tree ways do throw (.unsupported "no fair continuation")
  let (statement, finding, code) ← decideFinding g m lim c space base stateJson
  let .ok (_, _, _, es) := canonical g m | throw (.unsupported "model")
  let labels := es.zipIdx.map Family.labelOf
  let methods := fun key => ((labels.find? (·.key == key)).map (·.methods)).getD []
  let ordinary := labels.filter fun l =>
    ["init", "next", "assumptions", "invariants", "terminal", "deadlock", "fairness"].contains l.key
  let label := fun (l : Family.Label) => Json.mkObj [("key", .str l.key),
    ("position", Lean.toJson l.position), ("methods", Lean.toJson l.methods)]
  let reply := Json.mkObj [("schema_version", Lean.toJson r.schemaVersion),
    ("request_id", .str r.requestId), ("model", .str m), ("statement", .str statement),
    ("scope", scope base.filters), ("finding", finding), ("keys", .arr (keys.map place).toArray),
    ("properties", Lean.toJson (methods "properties")), ("labels", .arr (ordinary.map label).toArray),
    ("fairness", .arr (base.fairness.map instanceJson).toArray),
    ("duties", .arr ((dutiesOf c.base).map dutyJson).toArray),
    ("search_reported_states", Lean.toJson tree.count)]
  return (reply, code)

def dispatch (r : RequestBytes) (g : Graph) (cap : Nat) (header : Nat → ByteArray)
    (dutyJson : Duty → Json) (instanceJson : Instance → Json) (stateJson : V → Json)
    (reject : Reason → IO UInt32) : IO UInt32 := do
  match run r g dutyJson instanceJson stateJson with
  | .error why => reject why
  | .ok (reply, status) =>
    let bytes := reply.compress.toUTF8
    if bytes.size > cap then return ← reject (.exhausted "reply too large")
    let stdout ← IO.getStdout
    stdout.write (header bytes.size)
    stdout.write bytes
    stdout.flush
    return status

end F0.V11.Compiled.NativeFiltered

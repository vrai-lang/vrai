import NativeOddsSearch
import Lean.Data.Json

/-! Version 11. Search only proposes labels, ranks and starts. The sole
publication boundary is the complete report on one source and one cover. -/
namespace F0.V11.Compiled.NativeOdds

open Lean (Json toJson)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

private structure Inventory where
  settings : List String
  omitted : List (String × Nat)
  assumptions : Nat

private def inventory (g : Surface.Graph) (m : String) (c : ProbContext) :
    Except Reason Inventory := do
  unless (settingsD g m).isNone do throw (.unsupported "probability settings")
  let r := c.older.older.older.refined
  unless r.standings.isEmpty && r.refined.isEmpty && r.steps.setting.isNone do
    throw (.unsupported "refinements or step properties")
  let .ok (_, _, _, es) := canonical g m | throw (.invalid "model entries")
  if es.any (fun e => e matches .refines ..) then throw (.unsupported "refinements")
  let .ok (plan, []) := prepare g m | throw (.unsupported "filtered model")
  unless plan.pending.isEmpty && decide (coverageOf plan = c.base.scope) do
    throw (.unsupported "pending or inconsistent coverage")
  let names := es.map F0.Modules.key
  let excluded := plan.view.metadata.excluded.map fun (e, i) => (F0.Modules.key e, i)
  let skipped := ["expect", "inductive", "hidden"]
  unless excluded == names.zipIdx.filter (fun p => p.1 == "properties" || skipped.contains p.1) do
    throw (.unsupported "other omissions")
  let omitted := excluded.filter (fun p => p.1 != "properties")
  let assumptions := es.foldl (fun n e => match e with
    | .set k v _ => if k.text == "assumptions" then n + (listOf v).length else n
    | _ => n) 0
  return ⟨names, omitted, assumptions⟩

structure Checked (g : Surface.Graph) (m : String) where
  private mk ::
  context : ProbContext
  rows : List OddsMany.Entry
  sound : ∃ t es, OddsMany.Sound g m context.base.scope context t es rows

def certify {g : Surface.Graph} {m : String} (c : ProbContext) (bound : BoundD g m c.base.scope c)
    (t : Tree) (lim : OddsLimits) (es : List OddsMany.Evidence) : Except Reason (Checked g m) := do
  let steps := c.older.older.older.refined.steps
  if free : steps.context.constraints.isEmpty = true ∧ steps.properties.isEmpty = true then
    match ok : OddsMany.report c t lim es with
    | none => throw (.invalid "incomplete or invalid probability evidence")
    | some rows => return ⟨c, rows, ⟨t, es, OddsMany.report_sound bound
      ⟨List.isEmpty_iff.mp free.1, List.isEmpty_iff.mp free.2⟩ ok⟩⟩
  else throw (.unsupported "constraints or step properties")

private def operator : Question → String
  | .positivelyExists => "positively_exists"
  | .positivelyAll => "positively_all"
  | .almostSurely => "almost_surely"

private def answer (state : V → Json) (a : OddsMany.Entry) : Except Reason (Json × Bool) := do
  let (place, loss) ← (show Except Reason (Occurrence × Option V) from match a.out with
    | .holds [k] => pure (k, none)
    | .refuted k v => pure (k, some v)
    | _ => throw (.invalid "unexpected outcome"))
  unless decide (place = a.tag.place) do throw (.invalid "occurrence mismatch")
  return (Json.mkObj [("position", toJson place.position), ("index", toJson place.index),
    ("operator", .str (operator a.tag.quantifier)), ("result", .str (if loss.isSome then "no" else "yes")),
    ("start", (loss.map state).getD .null)], loss.isSome)

def check (r : RequestBytes) (g : Surface.Graph) (state : V → Json) :
    Except Reason (ByteArray × UInt32) := do
  let l := r.limits
  unless r.schemaVersion == 11 && matchesGraph r g do throw (.invalid "probability request")
  if l.maxStates > 10000 || l.maxSteps > 10000 || l.budget > 67108864 || l.timeoutMs > 30000 then
    throw (.exhausted "probability limits")
  match h : readD g r.model with
  | .error _ => throw (.unsupported "probability source")
  | .ok c =>
    let info ← inventory g r.model c
    let (t, es) ← propose c l
    let verified ← certify (g := g) (m := r.model) c ⟨h, rfl⟩ t ⟨l.maxStates, l.maxSteps⟩ es
    let rows ← verified.rows.mapM (answer state)
    let p := verified.context.base
    let json := Json.mkObj [("schema_version", toJson r.schemaVersion),
      ("request_id", .str r.requestId), ("model", .str r.model),
      ("settings", toJson info.settings), ("omitted", toJson info.omitted),
      ("assumptions", toJson info.assumptions), ("invariants", toJson p.invariants.length),
      ("deadlock", toJson p.deadlock), ("bounded", toJson p.bounded),
      ("terminal", toJson p.terminal.isSome), ("answers", toJson (rows.map Prod.fst))]
    return (json.compress.toUTF8, if rows.any Prod.snd then 1 else 0)

def dispatch (r : RequestBytes) (g : Surface.Graph) (state : V → Json) (header : Nat → ByteArray)
    (cap : Nat) (refusal : Reason → Json) : IO UInt32 := do
  let denied := fun why => (Json.mkObj [("schema_version", toJson r.schemaVersion),
    ("request_id", .str r.requestId), ("model", .str r.model), ("outcome", refusal why)]).compress.toUTF8
  let (bytes, status) := match check r g state with
    | .error why => (denied why, (15 : UInt32))
    | .ok (body, code) =>
      if body.size > cap then (denied (.exhausted "reply too large"), 15) else (body, code)
  if bytes.size > cap then return 15
  let stdout ← IO.getStdout
  stdout.write (header bytes.size)
  stdout.write bytes
  stdout.flush
  return status

end F0.V11.Compiled.NativeOdds

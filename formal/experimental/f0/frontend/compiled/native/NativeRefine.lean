import RefineJoin
import RefineFeed
import Surface.Json

/-! Native v7. The writer and renderer follow RefineJoinControls.
Only checkRefineBytes on the original request and graph can issue a reply. -/
namespace F0.V11.Compiled.NativeRefine
open F0.V11.Compiled.RefineJoin

-- Producer only. Charge the v3 codec's byte and allocation allowances
-- before each append, including the variable-sized source maps.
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

private def slot (k : Occurrence) : Put Unit := do
  nat k.position
  nat k.index

private def binding (b : RefinementBinding) : Put Unit := do
  slot b.slot
  vector text b.specPath
  vector text b.mapPath
  text b.specFile
  text b.mapFile
  text b.initFile
  text b.nextFile

private def frame (r : RequestBytes) (p : RefineFeed.Proposal) : Put Unit := do
  emit 7
  text r.model
  text r.requestId
  vector binding p.1
  match p.2 with
  | .holds t => emit 0; tree Temporal.maxDepth t
  | .fails tr f =>
    emit (match f with | .start _ => 1 | .step _ => 2)
    slot f.at_
    entries (min (states r.limits) (r.limits.maxSteps + 1)) state tr

def encode (r : RequestBytes) (e : RefineFeed.Proposal) : Except Reason ByteArray := do
  let (_, out) ← (frame r e).run ⟨ByteArray.empty, r.limits, 3 * cap r.limits⟩
  return out.bytes
end Write

private def searchLimits (r : RequestBytes) : ReachLimits :=
  ⟨10000, 10000, states r.limits, r.limits.maxSteps, cap r.limits, 20000000⟩

private def produce (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  unless r.schemaVersion == 7 && matchesGraph r g do throw (.invalid "request")
  let _ ← (deriveRoute g r.model).mapError fun _ => Reason.unsupported "refinement route"
  let p ← (RefineFeed.propose g r.model (searchLimits r)).mapError fun
    | .reach .starts => .exhausted "starts"
    | .reach .fanout => .exhausted "fanout"
    | .reach .states => .exhausted "states"
    | .reach .steps => .exhausted "steps"
    | .reach .bytes => .exhausted "proposal bytes"
    | .reach .fuel => .exhausted "fuel"
    | .reach .depth => .exhausted "depth"
    | .concrete => .unsupported "earlier concrete failure"
    | .selection _ => .unsupported "refinement settings"
    | .reach _ => .unsupported "incomplete search"
  Write.encode r p

private def policy : Limits := ⟨4096, 10000, 67108864, 30000⟩

open Lean (Json toJson)

private def duty : Duty → Json
  | .step => .str "step"
  | .range => .str "range"
  | .invariant i => .arr #[.str "invariant", toJson i]
  | .terminal i => .arr #[.str "terminal", toJson i]
  | .deadlock => .str "deadlock"

private def label (b : RefinementBinding) : Json :=
  .arr #[toJson b.slot.position, toJson b.slot.index, toJson b.specPath, toJson b.mapPath,
    .str b.specFile, .str b.mapFile, .str b.initFile, .str b.nextFile]

private def renderValue : Nat → V → Except String Json
  | 0, _ => .error "value depth"
  | _ + 1, .bool b => .ok (.bool b)
  | _ + 1, .int n => .ok (toJson n)
  | d + 1, .con k vs => do
    return Json.mkObj [("k", toJson k), ("a", .arr (← vs.mapM (renderValue d)).toArray)]
  | d + 1, .list vs => do return .arr (← vs.mapM (renderValue d)).toArray

-- Only the sealed outcome can reach the publisher. The wire order is
-- chronological, unlike the replay order in RefineStatementV11.
private def render (o : RefineJoin.Reply) : Except String (Json × UInt32) := do
  let header := Json.arr #[toJson o.schemaVersion, .str o.requestId, .str o.model,
    .str "RefineStatementV11.Claim", .str "full", .arr #[], .arr #[],
    .arr (o.plan.duties.map duty).toArray, .arr (o.plan.bindings.map label).toArray]
  match o.outcome, o.evidence with
  | .safe, .holds t =>
    return (.arr #[header, .arr #[.str "safe", toJson t.count]], 0)
  | .refinementViolation tr f, .fails .. =>
    let forward ← tr.reverse.mapM (renderValue Temporal.maxDepth)
    let tag := match f with | .start _ => "start" | .step _ => "step"
    let body := Json.arr #[.str tag, toJson f.at_.position, toJson f.at_.index, .arr forward.toArray]
    return (.arr #[header, body], 1)
  | _, _ => throw "unknown outcome"

private def checked (r : RequestBytes) (g : Surface.Graph) : Except Reason (ByteArray × UInt32) := do
  let l := r.limits
  unless l.maxStates == policy.maxStates && l.maxSteps == policy.maxSteps &&
      l.budget == policy.budget && l.timeoutMs == policy.timeoutMs do
    throw (.invalid "refinement limits")
  let bytes ← produce r g
  let reply ← checkRefineBytes r g bytes
  let (json, code) ← (render reply).mapError Reason.invalid
  let body := json.compress.toUTF8
  if body.size > 16777216 then throw (.exhausted "reply bytes")
  return (body, code)

def dispatch (r : RequestBytes) (g : Surface.Graph) (header : Nat → ByteArray)
    (refuse : Reason → IO UInt32) : IO UInt32 := do
  match checked r g with
  | .error why => refuse why
  | .ok (body, code) =>
    let stdout ← IO.getStdout
    stdout.write (header body.size)
    stdout.write body
    stdout.flush
    return code

end F0.V11.Compiled.NativeRefine

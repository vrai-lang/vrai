import TypeJoin
import ComposeFeed
import Surface.Json
import Lean.Elab.Command
import Lean.Elab.GuardMsgs
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.TypeJoin

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

#check_failure F0.V11.Compiled.TypeJoin.Reply.mk
#guard_msgs (drop info) in
#check_failure (fun (x : TypeJoin.Reply) => ({ x with model := "other" } : TypeJoin.Reply))

open Lean in
run_cmd do
  for root in [``selected, ``cap, ``states, ``Read.decode, ``Read.reason, ``report, ``full,
      ``TypeJoin.Reply, ``checkTypeBytes, ``Supports, ``Result, ``checkTypeBytes_sound,
      ``direct, ``checkTypeBytes_exclusive, ``ComposeMap.checkCompose_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected dependency {root} {axs.toList}"
    logInfo m!"AXIOMS {root} {axs.toList}"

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


private def place (p : Import.Place) : Put Unit := do
  text p.file
  nat p.index

private def origin : Import.Origin → Put Unit
  | .entry f m k => do emit 0; text f; text m; nat k
  | .value p => do emit 1; place p
  | .given p k => do emit 2; place p; nat k

private def frame (r : RequestBytes) (e : ComposeMap.Evidence) : Put Unit := do
  emit 5
  text r.model
  text r.requestId
  vector (fun b => do text b.effect; text b.handler; nat b.position) e.bindings
  match e.locations with
  | none => emit 0
  | some l =>
    emit 1
    vector place l.items
    vector origin l.origins
    vector (fun c => do text c.effect; text c.handler; text c.name) l.copies
  match e.proof with
  | .tree t => emit 0; tree Temporal.maxDepth t
  | .state tr i =>
    emit 1
    entries (min (states r.limits) (r.limits.maxSteps + 1)) state tr
    nat i

def encode (r : RequestBytes) (e : ComposeMap.Evidence) : Except Reason ByteArray := do
  let (_, out) ← (frame r e).run ⟨ByteArray.empty, r.limits, 3 * cap r.limits⟩
  return out.bytes
end Write

def describe : Reason → String
  | .invalid s => "invalid " ++ s
  | .unsupported s => "unsupported " ++ s
  | .exhausted s => "exhausted " ++ s

def produce (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  unless r.schemaVersion == 5 && matchesGraph r g && selected g do throw (.unsupported "route")
  let n := states r.limits
  let lim : ComposeFeed.Limits := ⟨1000000000, ⟨n, 10000, n, r.limits.maxSteps, cap r.limits, 10000000⟩⟩
  let e ← (ComposeFeed.propose g r.model lim).mapError fun
    | .reach .states => .exhausted "states"
    | .reach .steps => .exhausted "steps"
    | .reach .bytes => .exhausted "proposal bytes"
    | why => .unsupported (reprStr why)
  Write.encode r e

def policy : Limits := ⟨10000, 100000, 67108864, 30000⟩

open Lean (Json toJson)

private def originJson : Import.Origin → Json
  | .entry f m k => .arr #[.str "entry", .str f, .str m, toJson k]
  | .value p => .arr #[.str "value", .str p.file, toJson p.index]
  | .given p k => .arr #[.str "given", .str p.file, toJson p.index, toJson k]

private def places (l : ComposeMap.Locations) : Json :=
  .arr #[.arr (l.items.map fun p => Json.arr #[.str p.file, toJson p.index]).toArray,
    .arr (l.origins.map originJson).toArray,
    .arr (l.copies.map fun c => Json.arr #[.str c.effect, .str c.handler, .str c.name]).toArray]

private def renderValue : Nat → V → Except String Json
  | 0, _ => .error "value depth"
  | _ + 1, .bool b => .ok (.bool b)
  | _ + 1, .int n => .ok (toJson n)
  | d + 1, .con k vs => do
    return Json.mkObj [("k", toJson k), ("a", .arr (← vs.mapM (renderValue d)).toArray)]
  | d + 1, .list vs => do return .arr (← vs.mapM (renderValue d)).toArray

-- Only a sealed reply reaches the wire. The checked statement, ordered
-- source maps and physical predicate slot survive transport. Rust expects
-- forward observations, whereas ComposeCheck replays a reversed list.
def render (o : TypeJoin.Reply) : Except String (Json × UInt32) := do
  let x := report o.decision
  unless full x do throw "scope"
  let (statement, whereFrom) := match o.decision with
    | .direct _ => ("ComposeStatementV11.Claim", Json.arr #[])
    | .imported l _ => ("ComposeStatementV11.ImportClaim", places l)
  let bs := x.bindings.map fun b => Json.arr #[.str b.effect, .str b.handler, toJson b.position]
  let header := Json.arr #[toJson o.schemaVersion, .str o.requestId, .str o.model, .str "full",
    toJson x.idle, .arr #[.str statement, .arr bs.toArray, whereFrom]]
  match x.out, o.evidence.proof with
  | .safe, .tree t =>
    return (.arr #[header, .arr #[.str "safe", toJson t.count]], 0)
  | .violation tr (.predicateFalse i), .state _ _ =>
    let forward ← tr.reverse.mapM (renderValue Temporal.maxDepth)
    return (.arr #[header, .arr #[.str "predicateFalse", toJson i, .arr forward.toArray]], 1)
  | _, _ => throw "unknown outcome"

private def reject {α : Type} (label why : String) (x : Except Reason α) : IO Unit := do
  match x with
  | .ok _ => throw (.userError s!"accepted {label}")
  | .error bad =>
    unless describe bad == why do throw (.userError s!"{label}: expected {why}, got {describe bad}")
    IO.eprintln s!"REJECT {label} {why}"

private def controls (mode : String) (r : RequestBytes) (g : Surface.Graph) (b : ByteArray)
    (e : ComposeMap.Evidence) : IO Unit := do
  let bad := fun (label : String) (why : ComposeMap.Reason) (e' : ComposeMap.Evidence) => do
    let corrupt ← IO.ofExcept ((Write.encode r e').mapError describe)
    reject label ("invalid " ++ reprStr why) (checkTypeBytes r g corrupt)
  let withLimits := fun l => checkTypeBytes { r with limits := l } g b
  let lim := r.limits
  let n := ComposeMap.size e.proof
  let exact := { lim with maxStates := n, budget := b.size }
  let _ ← IO.ofExcept ((withLimits exact).mapError describe)
  reject "states-1" "exhausted states" (withLimits { lim with maxStates := n - 1 })
  reject "bytes-1" "exhausted proposal bytes" (withLimits { lim with budget := b.size - 1 })
  reject "writer-1" "exhausted proposal bytes"
    (Write.encode { r with limits := { lim with budget := b.size - 1 } } e)
  reject "trailing" "invalid trailing" (checkTypeBytes r g (b.push 0))
  reject "graph" "invalid graph identity" (checkTypeBytes r { g with entry := g.entry ++ "!" } b)
  reject "echo" "invalid request hash" (checkTypeBytes { r with requestId := r.requestId ++ "!" } g b)
  reject "schema" "unsupported version" (checkTypeBytes { r with schemaVersion := 4 } g b)
  match mode with
  | "inherited" =>
    let some l := e.locations | throw (.userError "no locations")
    let h :: hs := e.bindings | throw (.userError "no binding")
    let .entry file m k :: os := l.origins | throw (.userError "no origin")
    bad "handler" .bindings { e with bindings := { h with handler := h.handler ++ "!" } :: hs }
    bad "origin" .locations { e with locations := some { l with origins := .entry file m (k+1) :: os } }
    bad "import-as-direct" .locations { e with locations := none }
    let .state tr i := e.proof | throw (.userError "missing failure")
    unless tr.length == 2 && i == 0 do throw (.userError "expected single edge at slot zero")
    bad "slot" .predicate { e with proof := .state tr (i + 1) }
    let _ ← IO.ofExcept ((withLimits { lim with maxSteps := 1 }).mapError describe)
    reject "steps-1" "exhausted steps" (withLimits { lim with maxSteps := 0 })
  | "copies" =>
    let some l := e.locations | throw (.userError "no locations")
    let [a, b'] := l.copies | throw (.userError "expected two copies")
    bad "missing-copy" .locations { e with locations := some { l with copies := [a] } }
    bad "extra-copy" .locations { e with locations := some { l with copies := [a, b', a] } }
  | _ => throw (.userError "unknown controls")

-- The fixture driver supplies the entire frozen input in one line. No
-- reopening files and no alternate producer on any error.
def exercise (mode : String) : IO UInt32 := do
  let raw ← (← IO.getStdin).getLine
  let .arr #[.str id, .str m, .arr files, .str graph] ← IO.ofExcept (Lean.Json.parse raw)
    | throw (.userError "fixture")
  let g ← IO.ofExcept (Lean.Json.parse graph >>= Surface.decodeGraph)
  let mut inputs := #[]
  for file in files do
    let .arr #[.str path, .str sha, .str src] := file | throw (.userError "file")
    inputs := inputs.push (InputFile.mk path src.toUTF8 sha)
  let r : RequestBytes := ⟨5, id, g.entry, inputs.toList, graph.toUTF8, m, .plain, policy⟩
  let b ← IO.ofExcept ((produce r g).mapError describe)
  let o ← IO.ofExcept ((checkTypeBytes r g b).mapError describe)
  IO.eprintln s!"CHECKED {o.model} states={ComposeMap.size o.evidence.proof} bytes={b.size}"
  if mode != "plain" then controls mode r g b o.evidence
  let (j, rc) ← IO.ofExcept (render o)
  IO.println j.compress
  return rc

end F0.V11.Compiled.TypeJoin

def main (args : List String) : IO UInt32 := do
  try
    let [mode] := args | throw (.userError "arguments")
    F0.V11.Compiled.TypeJoin.exercise mode
  catch e =>
    IO.eprintln s!"REFUSED {e}"
    return 2

import RefineJoin
import RefineFeed
import Surface.Json
import Lean.Elab.Command
import Lean.Elab.GuardMsgs
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.RefineJoin

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

#check_failure F0.V11.Compiled.RefineJoin.Reply.mk
#guard_msgs (drop info) in
#check_failure (fun (x : RefineJoin.Reply) => ({ x with model := "other" } : RefineJoin.Reply))

open Lean in
run_cmd do
  for root in [``RoutePlan, ``deriveRoute, ``cap, ``states, ``Read.decode, ``Read.reason,
      ``refused, ``RefineJoin.Reply, ``limits, ``checkRefineBytes, ``Result, ``checkRefineBytes_sound,
      ``checkRefineBytes_exclusive, ``checkRefinement, ``checkRefinement_sound] do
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

def describe : Reason → String
  | .invalid s => "invalid " ++ s
  | .unsupported s => "unsupported " ++ s
  | .exhausted s => "exhausted " ++ s

def searchLimits (r : RequestBytes) : ReachLimits :=
  ⟨10000, 10000, states r.limits, r.limits.maxSteps, cap r.limits, 20000000⟩

def produce (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  unless r.schemaVersion == 7 && matchesGraph r g do throw (.invalid "request")
  let _ ← (deriveRoute g r.model).mapError fun why => Reason.unsupported (reprStr why)
  let p ← (RefineFeed.propose g r.model (searchLimits r)).mapError fun
    | .reach .starts => .exhausted "starts"
    | .reach .fanout => .exhausted "fanout"
    | .reach .states => .exhausted "states"
    | .reach .steps => .exhausted "steps"
    | .reach .bytes => .exhausted "proposal bytes"
    | .reach .fuel => .exhausted "fuel"
    | .reach .depth => .exhausted "depth"
    | why => .unsupported (reprStr why)
  Write.encode r p

def policy : Limits := ⟨4096, 10000, 67108864, 30000⟩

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
def render (o : RefineJoin.Reply) : Except String (Json × UInt32) := do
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

private def reject {α : Type} (label why : String) (x : Except Reason α) : IO Unit := do
  match x with
  | .ok _ => throw (.userError s!"accepted {label}")
  | .error bad =>
    unless describe bad == why do throw (.userError s!"{label}: expected {why}, got {describe bad}")
    IO.eprintln s!"REJECT {label} {why}"

private def cost (p : Program) : Tree → Nat
  | .leaf => 0
  | .node l v r => cost p l + (legal.steps p v).length + cost p r

private def meters (g : Surface.Graph) (m : String) : IO Unit := do
  let exact : ReachLimits := ⟨1, 1, 2, 5, 259, 13⟩
  let .ok _ := RefineFeed.propose g m exact | throw (.userError "exact meter")
  let stop := fun (lim : ReachLimits) (why : ReachStop) => do
    let .error (.reach e) := RefineFeed.propose g m lim | throw (IO.userError "missing stop")
    unless e = why do throw (IO.userError s!"wrong stop {repr e}")
    IO.eprintln s!"REJECT reach one short {repr why}"
  stop { exact with starts := 0 } .starts
  stop { exact with fanout := 0 } .fanout
  stop { exact with states := 1 } .states
  stop { exact with steps := 4 } .steps
  stop { exact with bytes := 258 } .bytes
  stop { exact with fuel := 12 } .fuel

private def controls (mode : String) (r : RequestBytes) (g : Surface.Graph) (b : ByteArray)
    (o : RefineJoin.Reply) : IO Unit := do
  let ls := o.plan.bindings
  let e := o.evidence
  let bad := fun label why ls' e' => do
    let corrupt ← IO.ofExcept ((Write.encode r (ls', e')).mapError describe)
    reject label why (checkRefineBytes r g corrupt)
  let withLimits := fun l => checkRefineBytes { r with limits := l } g b
  let .ok s := readS g r.model | throw (.userError "program")
  let (n, hops) := match e with
    | .holds t => (t.count, cost s.context.base t)
    | .fails tr _ => (tr.length, tr.length - 1)
  let exact := { r.limits with maxStates := n, maxSteps := hops, budget := b.size }
  let _ ← IO.ofExcept ((withLimits exact).mapError describe)
  reject "states-1" "exhausted states" (withLimits { exact with maxStates := n - 1 })
  if hops > 0 then
    reject "steps-1" "exhausted steps" (withLimits { exact with maxSteps := hops - 1 })
  reject "bytes-1" "exhausted proposal bytes" (withLimits { exact with budget := b.size - 1 })
  reject "writer-1" "exhausted proposal bytes"
    (Write.encode { r with limits := { exact with budget := b.size - 1 } } (ls,e))
  reject "trailing" "invalid trailing" (checkRefineBytes r g (b.push 0))
  reject "truncated" "invalid truncated" (checkRefineBytes r g (b.extract 0 (b.size - 1)))
  reject "graph" "invalid graph identity" (checkRefineBytes r { g with entry := g.entry ++ "!" } b)
  reject "echo" "invalid request hash" (checkRefineBytes { r with requestId := r.requestId ++ "!" } g b)
  reject "schema" "unsupported version" (checkRefineBytes { r with schemaVersion := 6 } g b)
  let x :: xs := ls | throw (.userError "missing request")
  bad "other target" "invalid target" ({ x with specPath := ["other"] } :: xs) e
  bad "other origin" "invalid map file" ({ x with mapFile := "other" } :: xs) e
  bad "spec provenance" "invalid spec file" ({ x with specFile := "other" } :: xs) e
  bad "start provenance" "invalid init file" ({ x with initFile := "other" } :: xs) e
  bad "step provenance" "invalid next file" ({ x with nextFile := "other" } :: xs) e
  match mode, e with
  | "cover", .holds _ => pure ()
  | "ordered", .holds _ =>
    let y :: rest := xs | throw (.userError "expected multiple bindings")
    bad "drop second" "invalid binding count" (x :: rest) e
    bad "reordered" "invalid binding order" (y :: x :: rest) e
    if x.specPath != y.specPath then
      bad "exchange targets" "invalid target"
        ({ x with specPath := y.specPath } :: { y with specPath := x.specPath } :: rest) e
    bad "exchange maps" "invalid mapping"
      ({ x with mapPath := y.mapPath } :: { y with mapPath := x.mapPath } :: rest) e
  | "pair", .holds _ =>
    meters g r.model
    bad "missing successor" ("invalid " ++ reprStr RefinementError.closure) ls
      (.holds (.node .leaf (.con 0 [.int 0]) .leaf))
  | "invariant", .holds _ =>
    unless o.plan.duties.any (fun | .invariant _ => true | _ => false) do
      throw (.userError "missing invariant")
  | "revisit", .fails tr (.step _) =>
    let vals := [0,1,2,3,4].map (fun i => V.con 0 [.int i])
    unless tr = [4,2,0].map (fun i => V.con 0 [.int i]) do throw (.userError "revisit parent")
    bad "known state as safe" ("invalid " ++ reprStr RefinementError.illegalEdge) ls
      (.holds (vals.foldr (fun v t => Tree.node .leaf v t) .leaf))
  | "step", .fails (w :: v :: rest) (.step k) =>
    bad "edge omitted" ("invalid " ++ reprStr RefinementError.invalidTrace) ls (.fails (w :: rest) (.step k))
    bad "wrong occurrence" ("invalid " ++ reprStr RefinementError.wrongOccurrence) ls
      (.fails (w :: v :: rest) (.step { k with index := k.index + 1 }))
  | "start", .fails [_] (.start _) => pure ()
  | _, _ => throw (.userError s!"unexpected outcome {mode}")
  IO.eprintln s!"PASS limits states={n} steps={hops} bytes={b.size}"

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
  let r : RequestBytes := ⟨7, id, g.entry, inputs.toList, graph.toUTF8, m, .plain, policy⟩
  if mode == "concrete" then
    reject "invariant first" ("unsupported " ++ reprStr RefineFeed.Stop.concrete) (produce r g)
    return 15
  let b ← IO.ofExcept ((produce r g).mapError describe)
  if mode == "pending" then
    reject "unearned full" "unsupported pending" (checkRefineBytes r g b)
    return 15
  let o ← IO.ofExcept ((checkRefineBytes r g b).mapError describe)
  if mode != "corpus" then controls mode r g b o
  let (j, rc) ← IO.ofExcept (render o)
  IO.print j.compress
  return rc

end F0.V11.Compiled.RefineJoin

def main (args : List String) : IO UInt32 := do
  try
    let [mode] := args | throw (.userError "arguments")
    F0.V11.Compiled.RefineJoin.exercise mode
  catch e =>
    IO.eprintln s!"REFUSED {e}"
    return 2

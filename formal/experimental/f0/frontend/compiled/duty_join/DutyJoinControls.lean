import DutyJoin
import DutyFeed
import Surface.Json
import Lean.Elab.Command
import Lean.Elab.GuardMsgs
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.DutyJoin

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

#check_failure F0.V11.Compiled.DutyJoin.Reply.mk
#guard_msgs (drop info) in
#check_failure (fun (x : DutyJoin.Reply) => ({ x with model := "other" } : DutyJoin.Reply))

open Lean in
run_cmd do
  for root in [``cap, ``states, ``steps, ``milliseconds, ``diagnostic, ``StateDuties, ``select, ``Read.decode, ``Read.reason,
      ``DutyJoin.Reply, ``checkDutyBytes, ``Result, ``checkDutyBytes_sound,
      ``DutyCheck.check_sound, ``StepBehavior.check_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected dependency {root} {axs.toList}"
    logInfo m!"AXIOMS {root} {axs.toList}"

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
end Write

def describe : Reason → String
  | .invalid s => "invalid " ++ s
  | .unsupported s => "unsupported " ++ s
  | .exhausted s => "exhausted " ++ s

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

private def search (r : RequestBytes) (g : Surface.Graph) : Except Reason DutyFeed.Proposal := do
  if r.schemaVersion != 6 then throw (.unsupported "version")
  unless matchesGraph r g do throw (.invalid "graph identity")
  if milliseconds r.limits == 0 then throw (.exhausted "timeout")
  let _ ← select g r.model
  let base : DutyFeed.Limits := {}
  let l := r.limits
  let b := { base.budget with bytes := cap l, units := cap l }
  (DutyFeed.propose ⟨states l, steps l, b⟩ g r.model).mapError stop

def propose (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  Write.encode r (← search r g).evidence


open Lean (Json toJson)

/-- Arrays have an exact arity. Both lists use zero-based (setting, slot).
The frozen request names the formulas, including unnamed expressions. -/
def render (o : DutyJoin.Reply) : Json :=
  let keys := o.duties.keys.map fun k => (k.position, k.index)
  let rules : List Json := match o.duties.steps with
    | none => []
    | some s => s.names.zipIdx.map fun pair => Json.arr #[toJson s.position, toJson pair.2, toJson pair.1]
  Json.arr #[toJson o.schemaVersion, toJson o.requestId, toJson o.model,
    toJson "BehaviorStatementV11.Claim", toJson "full", toJson "holds",
    toJson keys, toJson rules, toJson o.evidence.states.count,
    toJson o.state.assumptions, toJson o.state.invariants,
    toJson o.state.deadlock, toJson o.state.terminal]

private def reject {α : Type} (label why : String) (x : Except Reason α) : IO Unit := do
  match x with
  | .ok _ => throw (.userError s!"accepted {label}")
  | .error bad =>
    unless describe bad == why do throw (.userError s!"{label}: expected {why}, got {describe bad}")
    IO.eprintln s!"REJECT {label} {why}"

private def controls (r : RequestBytes) (g : Surface.Graph) (b : ByteArray)
    (e : StepBehavior.Evidence) : IO Unit := do
  let bad := fun (label why : String) (e' : StepBehavior.Evidence) => do
    let corrupt ← IO.ofExcept ((Write.encode r e').mapError describe)
    reject label ("invalid " ++ why) (checkDutyBytes r g corrupt)
  let withLimits := fun l => checkDutyBytes { r with limits := l } g b
  let lim := r.limits
  let n := e.states.count
  let exact := { lim with maxStates := n, budget := b.size }
  let _ ← IO.ofExcept ((withLimits exact).mapError describe)
  reject "time-1" "exhausted timeout" (withLimits { lim with timeoutMs := 0 })
  reject "producer time-1" "exhausted timeout"
    (propose { r with limits := { lim with timeoutMs := 0 } } g)
  let huge : Limits := ⟨10001, 10001, 67108865, 30001⟩
  unless states huge == 10000 && steps huge == 10000 && cap huge == 67108864 &&
      milliseconds huge == 30000 do throw (.userError "uncapped limits")
  reject "states-1" "exhausted states" (withLimits { lim with maxStates := n - 1 })
  reject "bytes-1" "exhausted proposal bytes" (withLimits { lim with budget := b.size - 1 })
  reject "writer-1" "exhausted proposal bytes"
    (Write.encode { r with limits := { lim with budget := b.size - 1 } } e)
  reject "cut" "invalid truncated" (checkDutyBytes r g (b.extract 0 (b.size - 1)))
  reject "trailing" "invalid trailing" (checkDutyBytes r g (b.push 0))
  reject "graph" "invalid graph identity" (checkDutyBytes r { g with entry := g.entry ++ "!" } b)
  reject "echo" "invalid request hash" (checkDutyBytes { r with requestId := r.requestId ++ "!" } g b)
  reject "schema" "unsupported version" (checkDutyBytes { r with schemaVersion := 4 } g b)
  reject "wire version" "invalid schema" (checkDutyBytes r g (b.set! 0 4))
  if e.products.length > 1 then
    bad "lost second" "missing property" { e with products := e.products.take 1 }
    bad "same position twice" "property order"
      { e with products := e.products.take 1 ++ e.products.take 1 ++ e.products.drop 2 }
    bad "swapped" "property order" { e with products := e.products.reverse }
    bad "extra" "extra property" { e with products := e.products ++ e.products }
  if let some s := e.steps then
    bad "omitted steps" "missing steps" { e with steps := none }
    bad "shifted" "step position" { e with steps := some { s with position := s.position + 1 } }
    bad "skipped rule" "step count" { e with steps := some { s with names := s.names.drop 1 } }
    if s.names.reverse != s.names then
      bad "step order" "step method" { e with steps := some { s with names := s.names.reverse } }
    bad "renamed" "step method" { e with steps := some { s with names := s.names.map (· ++ "!") } }

-- Try to pass genuine positive products off as evidence on adjacent models.
-- Correct the entire header and step list, so the checker has to examine
-- the failing duty. These models and assertions belong only to the tests.
private def challenge (r : RequestBytes) (g : Surface.Graph) (b : ByteArray)
    (e : StepBehavior.Evidence) : IO Unit := do
  let lim := r.limits
  let tight := { r with limits := { lim with maxSteps := 2 } }
  let _ ← IO.ofExcept ((checkDutyBytes tight g b).mapError describe)
  let small := { r with limits := { lim with maxSteps := 1 } }
  reject "steps-1" "exhausted steps" (checkDutyBytes small g b)
  reject "feed steps-1" "exhausted steps" (propose small g)
  reject "feed states-1" "exhausted states"
    (propose { r with limits := { lim with maxStates := 1 } } g)
  let sibling := fun (m : String) => { r with model := m, requestId := r.requestId ++ m }
  for (m, why) in [("bad_state", "closure"), ("bad_step", "step violation"),
      ("stuck", "closure"), ("bad_second", "product")] do
    let other := sibling m
    let (ctx, _) ← IO.ofExcept ((select g m).mapError describe)
    let payload ← IO.ofExcept ((Write.encode other { e with steps := ctx.refined.steps.setting }).mapError describe)
    reject m ("invalid " ++ why) (checkDutyBytes other g payload)
  for (m, why) in [("bad_assumption", "assumption false"), ("filtered", "constraints"),
      ("single_goal", "single property"), ("pending", "open refinement")] do
    reject m ("unsupported " ++ why) (checkDutyBytes (sibling m) g ByteArray.empty)

-- A separate diagnostic on the frozen request. This cannot construct a
-- Reply. The timed end-to-end request always goes through checkDutyBytes.
private def profile (r : RequestBytes) (g : Surface.Graph) : IO Unit := do
  let start ← IO.monoNanosNow
  let p ← IO.ofExcept ((search r g).mapError describe)
  let found ← IO.monoNanosNow
  IO.eprintln s!"PROFILE search_us={(found-start)/1000} edges={p.edges}"
  let enc ← IO.monoNanosNow
  let b ← IO.ofExcept ((Write.encode r p.evidence).mapError describe)
  let encoded ← IO.monoNanosNow
  IO.eprintln s!"PROFILE encode_us={(encoded-enc)/1000} bytes={b.size}"
  let before ← IO.monoNanosNow
  let (ctx, _) ← IO.ofExcept ((select g r.model).mapError describe)
  let selected ← IO.monoNanosNow
  let e ← IO.ofExcept (Read.decode r ctx b)
  let decoded ← IO.monoNanosNow
  IO.eprintln s!"PROFILE select_us={(selected-before)/1000} decode_us={(decoded-selected)/1000}"
  let check ← IO.monoNanosNow
  let d ← IO.ofExcept ((DutyCheck.check g r.model e).mapError diagnostic)
  let checked ← IO.monoNanosNow
  IO.eprintln s!"PROFILE check_us={(checked-check)/1000} properties={d.keys.length}"

def exercise (mode : String) : IO UInt32 := do
  let received ← IO.monoNanosNow
  let raw ← (← IO.getStdin).getLine
  let .arr #[.str id, .str m, .arr files, .str graph, limits] ← IO.ofExcept (Lean.Json.parse raw)
    | throw (.userError "fixture")
  let g ← IO.ofExcept (Lean.Json.parse graph >>= Surface.decodeGraph)
  let mut inputs := #[]
  for file in files do
    let .arr #[.str path, .str sha, .str src] := file | throw (.userError "file")
    inputs := inputs.push (InputFile.mk path src.toUTF8 sha)
  let .arr #[a, h, k, u] := limits | throw (.userError "limits")
  let ns ← IO.ofExcept a.getNat?
  let ne ← IO.ofExcept h.getNat?
  let nb ← IO.ofExcept k.getNat?
  let nt ← IO.ofExcept u.getNat?
  let policy : Limits := ⟨ns, ne, nb, nt⟩
  let r : RequestBytes := ⟨6, id, g.entry, inputs.toList, graph.toUTF8, m, .plain, policy⟩
  if mode == "profile" then
    profile r g
    return 0
  let start ← IO.monoNanosNow
  let proposal := propose r g
  if let .error why := proposal then
    IO.eprintln ("REFUSED " ++ describe why)
    return 15
  let b ← IO.ofExcept (proposal.mapError describe)
  let encoded ← IO.monoNanosNow
  let reply := checkDutyBytes r g b
  if let .error why := reply then
    IO.eprintln ("REFUSED " ++ describe why)
    return 15
  let o ← IO.ofExcept (reply.mapError describe)
  let checked ← IO.monoNanosNow
  IO.eprintln s!"HOLDS {o.model} cover_nodes={o.evidence.states.count} bytes={b.size}"
  IO.eprintln s!"TIMING input_us={(start-received)/1000} propose_us={(encoded-start)/1000} decode_check_us={(checked-encoded)/1000}"
  if mode == "checks" || mode == "challenge" then controls r g b o.evidence
  if mode == "raw" then
    -- One state and length-one loops, but two raw returns. This exercises
    -- Read.charge independently of the loop-length check in Read.way.
    let exact := { r with limits := { policy with maxStates := 1, maxSteps := 2 } }
    let _ ← IO.ofExcept ((checkDutyBytes exact g b).mapError describe)
    reject "raw returns-1" "exhausted steps"
      (checkDutyBytes { exact with limits := { exact.limits with maxSteps := 1 } } g b)
  if mode == "challenge" then challenge r g b o.evidence
  IO.println (render o).compress
  return 0

end F0.V11.Compiled.DutyJoin

def main (args : List String) : IO UInt32 := do
  try
    let [mode] := args | throw (.userError "arguments")
    F0.V11.Compiled.DutyJoin.exercise mode
  catch e =>
    IO.eprintln s!"CONTROL ERROR {e}"
    return 2

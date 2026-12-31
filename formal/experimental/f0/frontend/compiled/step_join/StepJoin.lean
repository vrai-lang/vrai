import StepBind
import StepFeed
import CheckBytes
import Surface.Json

/-! Version 4. Rust owns the snapshot and recomputes its id on both sides
of the native call. Only the source selects labels, model and scope.
The byte producer is untrusted. A checked reply stays indexed by the
original request and graph, including the exact proposal that replay saw. -/
namespace F0.V11.Compiled

namespace StepJoin

inductive Error where
  | version | graph | request | scope | rules | format | trailing | depth
  | bytes | states | steps | timeout | program
  | search (why : FeedStop)
  | bind (why : StepBindError)
  deriving DecidableEq, Repr

def request (r : RequestBytes) : StepRequest :=
  ⟨r.requestId, r.entry, r.files.map (·.path), r.model, r.limits.maxStates, r.limits.maxSteps⟩

def cap (r : RequestBytes) := min r.limits.budget 67108864

private def digest (s : String) : Bool :=
  s.utf8ByteSize == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def validate (r : RequestBytes) (g : Surface.Graph) : Except Error Unit := do
  if r.schemaVersion != 4 then throw .version
  if r.limits.timeoutMs == 0 || r.limits.timeoutMs > 30000 then throw .timeout
  unless digest r.requestId && r.files.all (digest ·.bytesSha256) do throw .request
  unless (request r).matchesGraph g do throw .graph
  if r.graphBytes.size > 67108864 then throw .bytes
  let some s := String.fromUTF8? r.graphBytes | throw .graph
  let .ok j := Lean.Json.parse s | throw .graph
  unless Surface.encGraph g == j do throw .graph

private def selection (g : Surface.Graph) (m : String) :
    Except Error (Listing × List SourceDraft.Setting) := do
  let .ok (p, _) := prepare g m | throw .program
  let .ok (some rules) := listing p m | throw .rules
  return (rules, StepStatementV11.uncovered p)

namespace Write

private abbrev M := StateT ByteArray (Except Error)

private def byte (limit : Nat) (k : UInt8) : M Unit := do
  if (← get).size ≥ limit then throw .bytes
  modify (·.push k)

private def number (limit : Nat) : Nat → Nat → M Unit
  | 0, _ => throw .format
  | d + 1, n => do
    if n < 128 then byte limit n.toUInt8
    else
      byte limit (128 + n % 128).toUInt8
      number limit d (n / 128)

private def nat (limit : Nat) := number limit Wire.maxDigits

private def text (limit : Nat) (s : String) : M Unit := do
  nat limit s.utf8ByteSize
  if (← get).size + s.utf8ByteSize > limit then throw .bytes
  modify (· ++ s.toUTF8)

private def value (l : Nat) : Nat → V → M Unit
  | 0, _ => throw .depth
  | d + 1, v => do
    match v with
    | .bool b => byte l (if b then 1 else 0)
    | .int (.ofNat n) => byte l 2; nat l n
    | .int (.negSucc n) => byte l 3; nat l n
    | .con k xs =>
      byte l 4; nat l k; nat l xs.length
      xs.forM (value l d)
    | .list xs =>
      byte l 5; nat l xs.length
      xs.forM (value l d)

private def tree (l : Nat) : Nat → Tree → M Unit
  | 0, _ => throw .depth
  | _ + 1, .leaf => byte l 0
  | d + 1, .node a v b => do
    byte l 1; tree l d a; value l Wire.maxDepth v; tree l d b

private def row (l : Nat) (vs : List V) : M Unit := do
  nat l vs.length
  vs.forM (value l Wire.maxDepth)

-- The exact graph echo also binds the root. Text and graph lengths are
-- checked before append. No candidate-controlled vector is preallocated.
def parts (r : RequestBytes) (rules : Listing) (omitted : List SourceDraft.Setting) :
    Except Error (ByteArray × Nat × Nat) := do
  let l := cap r
  let write : M (Nat × Nat) := do
    byte l 4
    text l r.requestId
    text l r.model
    nat l r.graphBytes.size
    if (← get).size + r.graphBytes.size > l then throw .bytes
    modify (· ++ r.graphBytes)
    let scopeAt := (← get).size
    match omitted with
    | [] => byte l 0
    | [("expect", i)] => byte l 1; nat l i
    | _ => throw .scope
    let rulesAt := (← get).size
    nat l rules.position
    nat l rules.names.length
    rules.names.forM (text l)
    return (scopeAt, rulesAt)
  let (positions, h) ← write.run ByteArray.empty
  return (h, positions)

def header (r : RequestBytes) (rules : Listing) (omitted : List SourceDraft.Setting) :
    Except Error ByteArray :=
  (parts r rules omitted).map Prod.fst

def payload (l : Nat) (start : ByteArray) (e : StepEvidence) : Except Error ByteArray := do
  let write : M Unit := do
    match e with
    | .tree t rows =>
      byte l 0; tree l Wire.maxDepth t
      nat l rows.length
      rows.forM (row l)
    | .state tr i => byte l 1; nat l i; row l tr
    | .edge tr i => byte l 2; nat l i; row l tr
  return (← write.run start).2

end Write

def produce (r : RequestBytes) (g : Surface.Graph) : Except Error ByteArray := do
  validate r g
  let (labels, omitted) ← selection g r.model
  let h ← Write.header r labels omitted
  let lim : ReachLimits := ⟨10000, 10000, min r.limits.maxStates 10000,
    min r.limits.maxSteps 10000, cap r - h.size, 20000000⟩
  let (rules, e) ← (feedStep g r.model lim).mapError Error.search
  unless rules = labels do throw .rules
  Write.payload (cap r) h e

namespace Read
open Wire (Cursor)

private def parsed {α} : Option α → Except Error α
  | none => .error .format
  | some x => .ok x

private def nat (c : Cursor) : Except Error (Nat × Cursor) :=
  parsed (Wire.number Wire.maxDigits c)

-- Wire.value checks remaining bytes before descending into each vector.
-- Each entry consumes at least one fresh octet, bounding list cells
-- (including reversals) by twice the byte budget over the whole parse.
private def values (bound : Nat) (why : Error) (c : Cursor) : Except Error (List V × Cursor) := do
  let (n, c) ← nat c
  if n > bound then throw why
  if n > c.bytes.size - c.pos then throw .format
  parsed (Wire.many (Wire.value Wire.maxDepth) n c [])

private def tree : Nat → Nat → Cursor → Except Error (Tree × Nat × Cursor)
  | 0, _, _ => throw .depth
  | d + 1, left, c => do
    let (tag, c) ← parsed (Wire.octet c)
    if tag == 0 then return (.leaf, left, c)
    if tag != 1 then throw .format
    if left == 0 then throw .states
    let (a, left, c) ← tree d (left - 1) c
    let (v, c) ← parsed (Wire.value Wire.maxDepth c)
    let (b, left, c) ← tree d left c
    return (.node a v b, left, c)

def decode (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) : Except Error StepProposal := do
  if b.size > cap r then throw .bytes
  validate r g
  let (rules, omitted) ← selection g r.model
  let (h, s, l) ← Write.parts r rules omitted
  for i in [:h.size] do
    if h[i]? != b[i]? then throw (if i ≥ l then .rules else if i ≥ s then .scope else .request)
  let (tag, c) ← parsed (Wire.octet ⟨b, h.size⟩)
  let states := min r.limits.maxStates 10000
  let steps := min r.limits.maxSteps 10000
  let (e, rest) ← (do
    if tag == 0 then
      let (t, left, c) ← tree Wire.maxDepth states c
      let (n, c) ← nat c
      if n != states - left then throw .states
      if n > b.size - c.pos then throw .format
      let mut rows := []
      let mut remaining := steps
      let mut cur := c
      for _ in [:n] do
        let (vs, next) ← values remaining .steps cur
        remaining := remaining - vs.length
        rows := vs :: rows
        cur := next
      return (StepEvidence.tree t rows.reverse, cur)
    if tag != 1 && tag != 2 then throw .format
    let (slot, c) ← nat c
    let (tr, c) ← values (min states (steps + 1)) (if states ≤ steps + 1 then .states else .steps) c
    return (if tag == 1 then StepEvidence.state tr slot else StepEvidence.edge tr slot, c))
  if rest.pos != b.size then throw .trailing
  return ⟨request r, rules, omitted, e⟩

end Read

structure Checked (r : RequestBytes) (g : Surface.Graph) (bytes : ByteArray) where
  private mk ::
  proposal : StepProposal
  reply : StepReply
  decoded : Read.decode r g bytes = .ok proposal
  bound : StepBinding (request r) g proposal reply

end StepJoin

open StepJoin in
def checkStepBytes (r : RequestBytes) (g : Surface.Graph) (bytes : ByteArray) :
    Except StepJoin.Error (Checked r g bytes) :=
  match h : Read.decode r g bytes with
  | .error why => .error why
  | .ok p =>
    match ok : checkStepBind (StepJoin.request r) g p with
    | .error why => .error (.bind why)
    | .ok o => .ok ⟨p, o, h, checkStepBind_sound ok⟩

namespace StepJoin

-- Only a replayed, graph-indexed result can be rendered. Charge before
-- extending the reply, including the forward trace. Strings are escaped
-- by Lean's JSON printer and integers remain exact.
private abbrev Output := StateT ByteArray (Except Error)

private def emit (s : String) : Output Unit := do
  if (← get).size + s.utf8ByteSize > 16777216 then throw .bytes
  modify (· ++ s.toUTF8)

private def quoted (s : String) : Output Unit := do
  if (← get).size + 2 + 6 * s.utf8ByteSize > 16777216 then throw .bytes
  emit (Lean.Json.str s).compress

private def arrayOf {α} (f : α → Output Unit) (xs : List α) : Output Unit := do
  emit "["
  let mut first := true
  for x in xs do
    if !first then emit ","
    first := false
    f x
  emit "]"

private def state : Nat → V → Output Unit
  | 0, _ => throw .depth
  | d + 1, v => do
    match v with
    | .bool b => emit (toString b)
    | .int i => emit (toString i)
    | .list xs => arrayOf (state d) xs
    | .con k xs =>
      emit "{\"k\":"; emit (toString k); emit ",\"a\":"
      arrayOf (state d) xs
      emit "}"

private def failure (name : String) (slot : Nat) (tr : List V) : Output Unit := do
  quoted name
  emit ",\"answer\":{\"slot\":"
  emit (toString slot)
  emit ",\"trace\":"
  arrayOf (state Wire.maxDepth) tr.reverse

def render {r g bytes} (x : Checked r g bytes) : Except Error (UInt32 × ByteArray) := do
  let o := x.reply
  let write : StateT ByteArray (Except Error) UInt32 := do
    emit "{\"schema_version\":4,\"statement\":\"StepStatementV11.Claim\",\"request_id\":"
    quoted r.requestId
    emit ",\"model\":"; quoted r.model
    emit ",\"position\":"; emit (toString o.rules.position)
    emit ",\"rules\":"; arrayOf quoted o.rules.names
    match o.scope with
    | .Full => emit ",\"scope\":\"full\",\"expect\":null"
    | .Projected ("expect", i) [] =>
      emit ",\"scope\":\"projected\",\"expect\":"; emit (toString i)
    | _ => throw .scope
    emit ",\"kind\":"
    match o.evidence with
    | .tree t _ =>
      emit "\"safe\",\"answer\":{\"states\":"; emit (toString t.count)
      emit ",\"edges\":"; emit (toString o.evidence.edges)
    | .state tr i => failure "state" i tr
    | .edge tr i => failure "edge" i tr
    emit "}}"
    return match o.evidence with | .tree .. => 0 | _ => 1
  write.run ByteArray.empty

end StepJoin

end F0.V11.Compiled

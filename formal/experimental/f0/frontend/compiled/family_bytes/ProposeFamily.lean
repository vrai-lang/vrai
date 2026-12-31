import CheckFamilyBytes
import ProductFeed
import MarkFeed
import MemoFeed

/-! Untrusted v3 producer. No IO, graph decoder, test runner or fallback. -/
namespace F0.V11.Compiled
namespace Family
namespace Write

-- Check space before each append, including text and variable-width integers.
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

private def label (x : Label) : Put Unit := do
  text x.key
  nat x.position
  nat x.methods.length
  for name in x.methods do text name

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
    let n := min lim.maxSteps lim.maxStates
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

private def product (t : Tree) (p : Proof) : Put Unit := do
  tree Temporal.maxDepth t
  table way Temporal.maxDepth p.ways
  table (vector row) Temporal.maxDepth p.nodes
  entries (cap (← get).limits) arc p.arcs
  emptyCert Temporal.maxDepth p.empty

private def loop (l : Loop V) : Put Unit := do
  let lim := (← get).limits
  entries (min lim.maxStates lim.maxSteps) state l.states
  nat l.stem.length

private def marks : Nat → Marks → Put Unit
  | 0, _ => throw (.exhausted "marks depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .two x y => do emit 1; marks d x; marks d y
  | d + 1, .ranked r x => do emit 2; table nat Temporal.maxDepth r; marks d x

private def memo : Nat → Memo → Put Unit
  | 0, _ => throw (.exhausted "memo depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .node now x y => do emit (if now then 2 else 1); memo d x; memo d y

private def start (r : RequestBytes) (d : FamilyPlan) (tag : UInt8) : Put Unit := do
  emit tag
  text r.model
  text r.requestId
  nat d.labels.length
  for x in d.labels do label x
  nat d.place.position
  nat d.place.index

private def frame (r : RequestBytes) (d : FamilyPlan) : Payload → Put Unit
  | .proof t p => do start r d 1; product t p
  | .loop l => do start r d 2; loop l
  | .behavior (.holds t (.whole p)) => do start r d 3; product t p
  | .behavior (.holds _ (.parts _)) => throw (.unsupported "conjunct products")
  | .behavior (.refuted l none) => do start r d 4; loop l
  | .behavior (.refuted l (some t)) => do start r d 5; tree Temporal.maxDepth t; loop l
  | .branch t x a => do
    start r d 6
    tree Temporal.maxDepth t
    marks Temporal.maxDepth x
    match a with
    | .holds => emit 0
    | .start v => emit 1; state v
    | .path vs =>
      let lim := (← get).limits
      emit 2
      entries (min lim.maxStates (lim.maxSteps + 1)) state vs
  | .past (.tree t (.past hs)) => do
    start r d 7
    tree Temporal.maxDepth t
    table (vector (memo Temporal.maxDepth)) Temporal.maxDepth hs
  | .past (.tree t (.due due)) => do
    start r d 8
    tree Temporal.maxDepth t
    nat due.changes
    table nat Temporal.maxDepth due.left
  | .past (.loop l miss) => do start r d 9; loop l; nat miss.at_; nat miss.far

def measured (r : RequestBytes) (d : FamilyPlan) (e : Payload) :
    Except Reason (ByteArray × Nat) := do
  let (_, out) ← (frame r d e).run ⟨ByteArray.empty, r.limits, units r.limits⟩
  return (out.bytes, units r.limits - out.left)

def encode (r : RequestBytes) (d : FamilyPlan) (e : Payload) : Except Reason ByteArray :=
  (measured r d e).map Prod.fst

end Write

-- No filters, step obligations or refinement requests survive dispatch.
-- Visit each reachable state once and stop before inserting past the cap.
private abbrev Seen := Std.TreeMap V Unit V.cmp

private def enqueue (n : Nat) (seen : Seen) (todo : List V) (vs : List V) :
    Except Reason (Seen × List V) := do
  let mut seen := seen
  let mut todo := todo
  for v in vs do
    if !seen.contains v then
      if seen.size ≥ n then throw (.exhausted "states")
      seen := seen.insert v ()
      todo := v :: todo
  return (seen, todo)

private def visit (n : Nat) (p : Program) : Nat → Seen → List V → Except Reason (Array V)
  | _, seen, [] => .ok seen.keysArray
  | 0, _, _ :: _ => .error (.exhausted "states")
  | fuel + 1, seen, v :: vs => do
    match p.look v with
    | .fault => throw (.unsupported "evaluation fault")
    | .gap .fuel => throw (.exhausted "evaluation fuel")
    | .gap _ => throw (.unsupported "evaluation gap")
    | .ok (_, some _) => throw (.unsupported "state failure")
    | .ok (ws, none) =>
      let (seen, todo) ← enqueue n seen vs ws
      visit n p fuel seen todo

private def balanced (xs : Array V) : Nat → Nat → Nat → Except Reason Tree
  | 0, _, _ => .error (.exhausted "tree depth")
  | fuel + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some v := xs[mid]? | throw (.invalid "tree index")
    return .node (← balanced xs fuel lo mid) v (← balanced xs fuel (mid + 1) hi)

def cover (n : Nat) (p : Program) : Except Reason (Tree × List V) := do
  if p.starts.isEmpty then throw (.unsupported "no starts")
  let (seen, todo) ← enqueue n ∅ [] p.starts
  let xs ← visit n p n seen todo
  return (← balanced xs Temporal.maxDepth 0 xs.size, xs.toList)

private def productReason : ProductFeed.Stop → Reason
  | .exhausted s => .exhausted s
  | why => .unsupported (reprStr why)

private def markReason : MarkFeed.Stop → Reason
  | .exhausted s => .exhausted s
  | .timeout => .exhausted "evaluation fuel"
  | why => .unsupported (reprStr why)

private def memoReason : MemoFeed.Stop → Reason
  | .exhausted s => .exhausted s
  | why => .unsupported (reprStr why)

def produce (lim : Limits) (target : Target) (closed : Tree × List V) :
    Except Reason Payload := do
  let budget : ProductFeed.Budget := { bytes := cap lim, units := units lim }
  let work := min (cap lim) 10000000
  match target with
  | .temporal c =>
    match ← (ProductFeed.temporal budget c closed).mapError productReason with
    | .inl p => return .proof closed.1 p
    | .inr l => return .loop l
  | .behavior c =>
    let (e, t) ← (ProductFeed.behavior budget c closed).mapError productReason
    match e, t with
    | .inl p, some tree => return .behavior (.holds tree (.whole p))
    | .inl _, none => throw (.invalid "missing tree")
    | .inr l, _ => return .behavior (.refuted l t)
  | .branch c =>
    let (t, x, a) ← (MarkFeed.supply ⟨lim.maxStates + 1, lim.maxSteps + 1, 64, work⟩ c closed).mapError markReason
    match a with
    | none => return .branch t x .holds
    | some (.start v) => return .branch t x (.start v)
    | some (.path vs) => return .branch t x (.path vs)
    | some (.run _) => throw (.unsupported "branch run")
  | .past c =>
    let budget : MemoFeed.Budget := ⟨min work (lim.maxStates * 64), lim.maxSteps, work, work⟩
    match ← (MemoFeed.supply budget c closed).mapError memoReason with
    | .inl x => return .past (.tree closed.1 x)
    | .inr (l, miss) => return .past (.loop l miss)

end Family

def proposeFamily (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  if r.schemaVersion != 3 then throw (.unsupported "version")
  unless matchesGraph r g do throw (.invalid "graph identity")
  let d ← (Family.deriveRoute g r.model).mapError Family.routeReason
  let closed ← Family.cover r.limits.maxStates d.target.base.steps.context.base
  let e ← Family.produce r.limits d.target closed
  Family.Write.encode r d e

end F0.V11.Compiled

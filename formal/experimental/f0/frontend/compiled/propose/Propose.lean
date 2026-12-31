import CheckBytes
import Std.Data.TreeMap

/-! Untrusted breadth-first proposals for plain full safety. CheckBytes does
not import this module. Only checkBytes can issue the result. -/
namespace F0.V11.Compiled

private abbrev Visited := Std.TreeMap V Unit V.cmp

-- The second component is the shared, last-first prefix before this state.
private structure Frontier where
  seen : Visited
  pending : List (V × List V)

-- V11Search.sift admits an entire successor list before checking its size.
-- Enforce the bound before inserting each distinct state, including starts.
private def enqueue (cap : Nat) (parents : List V) (q : Frontier) (ws : List V) :
    Except Reason Frontier :=
  ws.foldlM (fun (acc : Frontier) w => do
    if acc.seen.contains w then return acc
    if acc.seen.size ≥ cap then throw (.exhausted "states")
    return ⟨acc.seen.insert w (), (w, parents) :: acc.pending⟩) q

private def gapReason : SourceSem.Gap → Reason
  | .fuel => .exhausted "evaluation fuel"
  | _ => .unsupported "evaluation gap"

-- Process one breadth at a time. Stop retaining ancestors beyond the
-- witness edge limit, which does not bound the size of a closed cover.
private def layer (p : Program) (lim : Limits) (depth : Nat) :
    List (V × List V) → Frontier → Except Reason (Sum Evidence Frontier)
  | [], q => .ok (.inr q)
  | (v, parents) :: rest, q =>
    match p.look v with
    | .fault => .error (.unsupported "evaluation fault")
    | .gap g => .error (gapReason g)
    | .ok (_, some f) =>
      if depth > lim.maxSteps then .error (.exhausted "trail")
      else .ok (.inl (.trail (v :: parents) f))
    | .ok (ws, none) =>
      let path := if depth < lim.maxSteps then v :: parents else []
      match enqueue lim.maxStates path q ws with
      | .error why => .error why
      | .ok q' => layer p lim depth rest q'

-- keysArray is in V.cmp order. Split by index without copying subarrays.
private def balanced (xs : Array V) : Nat → Nat → Nat → Except Reason Tree
  | 0, _, _ => .error (.exhausted "tree depth")
  | fuel + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some v := xs[mid]? | throw (.invalid "tree index")
    let l ← balanced xs fuel lo mid
    let r ← balanced xs fuel (mid + 1) hi
    return .node l v r

-- Every nonempty breadth consumes at least one distinct state.
private def explore (p : Program) (lim : Limits) : Nat → Nat → Frontier → Except Reason Evidence
  | 0, _, _ => .error (.exhausted "states")
  | fuel + 1, depth, ⟨seen, pending⟩ =>
    match layer p lim depth pending.reverse ⟨seen, []⟩ with
    | .error why => .error why
    | .ok (.inl e) => .ok e
    | .ok (.inr q) =>
      if q.pending.isEmpty then
        Evidence.tree <$> balanced q.seen.keysArray Wire.maxDepth 0 q.seen.size
      else explore p lim fuel (depth + 1) q

/-! Size the selected evidence before allocating its byte buffer. The final
length check also catches drift from CheckBytes.Wire. -/
private def spend (left cost : Nat) : Except Reason Nat :=
  if cost > left then .error (.exhausted "proposal bytes") else .ok (left - cost)

private def numberCost (left n : Nat) : Except Reason Nat :=
  let digits := n.log2 / 7 + 1
  if digits > Wire.maxDigits then .error (.unsupported "integer width") else spend left digits

private def valueCost : Nat → Nat → V → Except Reason Nat
  | 0, _, _ => .error (.exhausted "value depth")
  | fuel + 1, left, v => do
    let left ← spend left 1
    match v with
    | .bool _ => return left
    | .int (.ofNat n) | .int (.negSucc n) => numberCost left n
    | .con k vs =>
      let left ← numberCost left k
      let left ← numberCost left vs.length
      vs.foldlM (fun n w => valueCost fuel n w) left
    | .list vs =>
      let left ← numberCost left vs.length
      vs.foldlM (fun n w => valueCost fuel n w) left

private def treeCost (left : Nat) : Tree → Except Reason Nat
  | .leaf => spend left 1
  | .node l v r => do
    let left ← spend left 1
    let left ← treeCost left l
    let left ← valueCost Wire.maxDepth left v
    treeCost left r

private def remaining (cap : Nat) (e : Evidence) : Except Reason Nat := do
  let left ← spend cap 1
  match e with
  | .tree t => treeCost left t
  | .trail tr f =>
    let left ← spend left 1
    let left ← match f with
      | .predicateFalse i | .predicateFault i => numberCost left i
      | _ => pure left
    let left ← numberCost left tr.length
    tr.foldlM (valueCost Wire.maxDepth) left

/-- Produce internal evidence only. Pass successful bytes unchanged to
checkBytes on the same request and graph. The supervisor owns timeoutMs. -/
def propose (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  if r.schemaVersion ≠ 1 then throw (.unsupported "version")
  unless matchesGraph r g do throw (.invalid "graph identity")
  unless SourceStatementV11.describes g r.model .Full [] .full do
    throw (.unsupported "scope, filters or pending duties")
  let p : Program ← match read g r.model with
    | .error (.gap gap) => throw (gapReason gap)
    | .error _ => throw (Reason.unsupported "program")
    | .ok p => pure p
  if p.scope ≠ .full then throw (.unsupported "projection")
  if p.starts.isEmpty then throw (.unsupported "empty start")
  let q ← enqueue r.limits.maxStates [] ⟨∅, []⟩ p.starts
  let e ← explore p r.limits r.limits.maxStates 0 q
  let cap := min r.limits.budget 67108864
  let left ← remaining cap e
  let bytes ← encodeEvidence e
  if bytes.size > cap then throw (.exhausted "proposal bytes")
  if bytes.size + left ≠ cap then throw (.invalid "encoding size")
  return bytes

end F0.V11.Compiled

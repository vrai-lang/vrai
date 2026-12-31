import CheckFilteredBytes
import Std.Data.TreeMap

/-! Untrusted v2 proposals. No dependency from the checking proof to this search. -/
namespace F0.V11.Compiled

namespace FilteredSearch

structure Work where
  seen : Std.TreeMap V Unit V.cmp
  next : List (V × List V)

def gap : SourceSem.Gap → Reason
  | .fuel => .exhausted "evaluation fuel"
  | _ => .unsupported "evaluation gap"

/-- As in Search.sift, classify every incoming edge before deduplication.
Even a cut target must satisfy its state obligations. -/
def sift (c : Context) (limit : Nat) (prev : Option V) (parents : List V)
    (q : Work) (neighbors : List V) : Except Reason Work :=
  neighbors.foldlM (fun (acc : Work) w => do
    match c.lets prev w with
    | .fault => throw (.unsupported "filter fault")
    | .gap g => throw (gap g)
    | .ok false =>
      unless c.base.sound w do throw (.unsupported "excluded failure")
      return acc
    | .ok true =>
      if acc.seen.contains w then return acc
      if acc.seen.size ≥ limit then throw (.exhausted "states")
      return ⟨acc.seen.insert w (), (w, parents) :: acc.next⟩) q

def expand (c : Context) (lim : Limits) (depth : Nat) :
    List (V × List V) → Work → Except Reason (Sum Evidence Work)
  | [], acc => .ok (.inr acc)
  | (v, parents) :: rest, acc => do
    -- Inspect the raw step. A cut removing all successors is not a deadlock.
    match c.base.look v with
    | .gap g => throw (gap g)
    | .fault => throw (.unsupported "evaluation fault")
    | .ok (_, some f) =>
      if depth > lim.maxSteps then throw (.exhausted "trail")
      return .inl (.trail (v :: parents) f)
    | .ok (ws, none) =>
      let path := if depth < lim.maxSteps then v :: parents else []
      let q ← sift c lim.maxStates (some v) path acc ws
      expand c lim depth rest q

def cover (keys : Array V) : Nat → Nat → Nat → Except Reason Tree
  | 0, _, _ => .error (.exhausted "tree depth")
  | fuel + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some v := keys[mid]? | throw (.invalid "tree index")
    let l ← cover keys fuel lo mid
    let r ← cover keys fuel (mid + 1) hi
    return .node l v r

def bfs (c : Context) (lim : Limits) : Nat → Nat → Work → Except Reason Evidence
  | 0, _, _ => .error (.exhausted "states")
  | fuel + 1, depth, q => do
    match ← expand c lim depth q.next.reverse ⟨q.seen, []⟩ with
    | .inl witness => return witness
    | .inr layer =>
      if layer.next.isEmpty then
        return .tree (← cover layer.seen.keysArray Wire.maxDepth 0 layer.seen.size)
      bfs c lim fuel (depth + 1) layer

-- Size the evidence before allocating the buffer. The byte codec also
-- rejects excessive depths and integers wider than its canonical encoding.
def digits (n : Nat) : Nat := n.log2 / 7 + 1

def valueBytes : Nat → V → Except Reason Nat
  | 0, _ => .error (.exhausted "value depth")
  | fuel + 1, v => do
    match v with
    | .bool _ => return 1
    | .int (.ofNat n) | .int (.negSucc n) => return 1 + digits n
    | .con k vs =>
      vs.foldlM (fun acc w => do return acc + (← valueBytes fuel w))
        (1 + digits k + digits vs.length)
    | .list vs =>
      vs.foldlM (fun acc w => do return acc + (← valueBytes fuel w)) (1 + digits vs.length)

def treeBytes : Tree → Except Reason Nat
  | .leaf => .ok 1
  | .node l v r => do
    return 1 + (← treeBytes l) + (← valueBytes Wire.maxDepth v) + (← treeBytes r)

def evidenceBytes : Evidence → Except Reason Nat
  | .tree t => do return 1 + (← treeBytes t)
  | .trail tr f => do
    let tag ← Wire.putFailure ByteArray.empty f
    tr.foldlM (fun acc w => do return acc + (← valueBytes Wire.maxDepth w))
      (1 + tag.size + digits tr.length)

end FilteredSearch

open FilteredSearch in
def proposeFiltered (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  if r.schemaVersion ≠ 2 then throw (.unsupported "version")
  unless matchesGraph r g do throw (.invalid "graph identity")
  let c : Context ← match readC g r.model with
    | .error (.gap why) => throw (gap why)
    | .error _ => throw (Reason.unsupported "program")
    | .ok c => pure c
  let ks := SourceStatementV11.slots (sourceFilters c)
  if ks.isEmpty then throw (.unsupported "empty filters")
  unless SourceStatementV11.describes g r.model .Full ks .full do
    throw (.unsupported "incomplete scope")
  let first ← sift c r.limits.maxStates none [] ⟨∅, []⟩ c.base.starts
  if first.next.isEmpty then throw (.unsupported "no admitted start")
  let e ← bfs c r.limits r.limits.maxStates 0 first
  let size ← evidenceBytes e
  if size > min r.limits.budget 67108864 then throw (.exhausted "proposal bytes")
  let bytes ← encodeEvidence e
  if bytes.size ≠ size then throw (.invalid "encoding size")
  return bytes

end F0.V11.Compiled

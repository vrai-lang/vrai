import V11Refine
import V11Replay
import Std.Data.TreeMap

/-! Untrusted breadth-first proposals. The input reader has already
materialized the starts. No search result is a checked answer. -/
namespace F0.V11.Compiled

structure ReachLimits where
  starts : Nat
  fanout : Nat
  states : Nat
  steps : Nat
  bytes : Nat
  fuel : Nat

local instance : Repr Occurrence where
  reprPrec k _ := repr (k.position, k.index)

inductive ReachStop where
  | starts | fanout | states | steps | bytes | fuel | depth
  | noStart | filters | refinements | expansion | gap | fault | deadlock
  | stepFault (slot : Nat)
  | mapFault (at_ : Occurrence) | specInitFault (at_ : Occurrence) | specNextFault (at_ : Occurrence)
  | inconsistent
  deriving DecidableEq, Repr

inductive ReachEvidence where
  /-- States in V.cmp order. Rows are aligned with the states and retain
  raw action order and multiplicity, including edges to old states. -/
  | closed (tree : Tree) (states : List V) (rows : List (List V))
  /-- The failing target comes first, the initial state last. -/
  | state (trace : List V) (slot : Nat)
  | edge (trace : List V) (slot : Nat)

namespace BoundedReach

private def spend (left n : Nat) (why : ReachStop) : Except ReachStop Nat :=
  if n > left then .error why else .ok (left - n)

private def digits (n : Nat) : Nat := n.log2 / 7 + 1

/-- Reserve a tag and base-128 magnitude, arity and constructor fields
before retaining a value. This is a budget for the typed payload, not
a wire encoder. Depth also bounds descent through nested values. -/
private def chargeValue : Nat → Nat → V → Except ReachStop Nat
  | 0, _, _ => .error .depth
  | d + 1, left, v => do
    let left ← spend left 1 .bytes
    match v with
    | .bool _ => return left
    | .int (.ofNat n) | .int (.negSucc n) => spend left (digits n) .bytes
    | .con k vs =>
      let left ← spend left (digits k + digits vs.length) .bytes
      vs.foldlM (chargeValue d) left
    | .list vs =>
      let left ← spend left (digits vs.length) .bytes
      vs.foldlM (chargeValue d) left

private def gap : SourceSem.Gap → ReachStop
  | .fuel => .fuel
  | _ => .gap

-- One root branch per expansion. Splitting it into k branches consumes
-- k-1 more slots. A disabled branch never refunds its slot, including
-- when a later bind produces no outputs. Each ret (even a bind input)
-- also spends a step and its value bytes before growing a result list.
private structure Meter where
  forks : Nat
  steps : Nat
  bytes : Nat
  fuel : Nat
  fault : Bool := false
  starts : Option Nat := none

private abbrev M := StateT Meter (Except ReachStop)

private def splitChoice (n : Nat) : M Unit := do
  let q ← get
  let forks ← liftM (spend q.forks (n - 1) .fanout)
  let fuel ← liftM (spend q.fuel n .fuel)
  set { q with forks, fuel }

/-- Preserve a fault across sibling branches. A later gap still stops
the entire expansion, as in Run.join. -/
private def after {α} (r : SourceSem.Res α) (out : List V) (k : α → M (List V)) : M (List V) :=
  match r with
  | .ok x => k x
  | .gap g => throw (gap g)
  | .fault => do
    modify fun q => { q with fault := true }
    return out

/-- Follow V11Core.runStep with a reversed accumulator. Only the chosen
branch of a guard, call or match is visited. A single expression (including
enabled) still uses the existing evaluator and its own resource limits. -/
private def dispatch (p : Prog) (ev : Eval) (sub : List V → Act → List V → M (List V))
    (env : List V) (a : Act) (out : List V) : M (List V) :=
  match a with
  | .ret e => do
    let q ← get
    let steps ← liftM (spend q.steps 1 .steps)
    let starts ← q.starts.mapM fun n => liftM (spend n 1 .starts)
    after (ev env e) out fun v => do
      let bytes ← liftM (chargeValue 128 q.bytes v)
      set { q with steps, bytes, starts }
      return v :: out
  | .require e b => after (ev env e) out (fun
    | .bool true => sub env b out
    | .bool false => pure out
    | _ => throw .gap)
  | .ite e t f => after (ev env e) out (fun
    | .bool b => sub env (if b then t else f) out
    | _ => throw .gap)
  | .let_ e b => after (ev env e) out fun v => sub (v :: env) b out
  | .call i args => after (evals (ev env) args) out fun vs => do
    let some b := p.acts[i]? | throw .gap
    sub (frame vs []) b out
  | .match_ part e arms => after (ev env e) out fun v =>
    after (select ev v env arms) out (fun
      | some (locals, b) => sub locals b out
      | none => if part then pure out else throw .gap)
  | .any e b => after (elements (ev env e)) out fun xs => do
    splitChoice xs.length
    xs.foldlM (fun acc x => sub (x :: env) b acc) out
  | .arms bs => do
    splitChoice bs.length
    bs.foldlM (fun acc b => sub env b acc) out
  | .bind l r => do
    let inputs ← sub env l []
    inputs.reverse.foldlM (fun acc x => sub (x :: env) r acc) out
  | .unused => throw .expansion

private def action (p : Prog) (ev : Eval) : Nat → List V → Act → List V → M (List V)
  | 0, _, _, _ => throw .depth
  | d + 1, env, a, out => do
    let q ← get
    let fuel ← liftM (spend q.fuel 1 .fuel)
    set { q with fuel }
    dispatch p ev (action p ev d) env a out

-- Store the charged images in request order alongside each discovered state.
-- They are local to this walk and never become part of the evidence.
private structure Row where
  next : List V := []
  images : Array (V × List V) := #[]

private abbrev Rows := Std.TreeMap V Row V.cmp

private structure Frontier where
  seen : Rows := ∅
  pending : List (V × List V) := []
  steps : Nat
  bytes : Nat
  fuel : Nat

-- An abstract expression must not launch a second, unmetered action
-- through enabled (including steps_to). Reuse evalStep for ordinary
-- expressions and refuse if it asks to run an action, even inside a call.
private def specInterp (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨fun env e => evalStep p (specInterp p n) env e,
      fun _ _ => .gap (.frame "nested action")⟩

-- One meter for concrete and abstract action nodes, choices, intermediate
-- bind results and final results. An init also caps returns by starts
-- (conservatively including its intermediate results).
private def expandAction (p : Prog) (ev : Eval) (lim : ReachLimits) (q : Frontier)
    (a : Act) (onFault : ReachStop) (starts : Option Nat := none) :
    Except ReachStop (List V × Frontier) := do
  let forks ← spend lim.fanout 1 .fanout
  let bytes ← spend q.bytes (digits lim.fanout) .bytes
  let (rev, rest) ← (action p ev 128 [] a []).run
    { forks, bytes, steps := q.steps, fuel := q.fuel, starts }
  if rest.fault then throw onFault
  return (rev.reverse, { q with steps := rest.steps, bytes := rest.bytes, fuel := rest.fuel })

private def expand (p : Program) (lim : ReachLimits) (q : Frontier) (v : V) :
    Except ReachStop (List V × Frontier) :=
  expandAction p.prog (eval p.prog budget) lim q (.call p.next [.lit v]) .fault

-- Refined.look evaluates next even for a stutter or the last target.
private def image (r : Refined) (ev : Eval) (lim : ReachLimits) (q : Frontier) (v : V) :
    Except ReachStop (V × List V × Frontier) := do
  let fuel ← spend q.fuel 1 .fuel
  match ev [] (.call r.map [.lit v]) with
  | .gap g => throw (gap g)
  | .fault => throw (.mapFault r.at_)
  | .ok a =>
    let bytes ← chargeValue 128 q.bytes a
    let (ws, rest) ← expandAction r.table ev lim { q with fuel, bytes }
      (.call r.next [.lit a]) (.specNextFault r.at_)
    return (a, ws, rest)

-- Compute each image and its full next action once, even on a stutter
-- or a failing endpoint. Reuse it on every incoming and outgoing edge.
private def inspect (c : RefineContext) (lim : ReachLimits) (q : Frontier)
    (source known : Option Row) (w : V) :
    Except ReachStop (Option Occurrence × Row × Frontier) := do
  let mut row := known.getD {}
  let mut acc := q
  let mut missed : Option Occurrence := none
  for r in c.refined, i in [0:c.refined.length] do
    let ev := (specInterp r.table budget).ev
    if known.isNone then
      let (b, ws, rest) ← image r ev lim acc w
      row := { row with images := row.images.push (b, ws) }
      acc := rest
    let some (b, _) := row.images[i]? | throw .inconsistent
    let mut ok := false
    match source with
      | none =>
        let (vs, rest) ← expandAction r.table ev lim acc (.call r.init [])
          (.specInitFault r.at_) (some lim.starts)
        acc := rest
        ok := mem b vs
      | some prev =>
        let some (a, ws) := prev.images[i]? | throw .inconsistent
        ok := a.same b || mem b ws
    if !ok && missed.isNone then missed := some r.at_
  return (missed, row, acc)

inductive Proposal where
  | concrete (e : ReachEvidence)
  | refinement (reverseTrace : List V) (failure : RefineFailure)

-- Program.look consults terminal last, only for a clean empty row.
private def emptyRow (p : Program) (v : V) : Except ReachStop Unit := do
  unless p.deadlock do return ()
  let some t := p.terminal | throw .deadlock
  match predOf (eval p.prog budget [] (.call t [.lit v])) with
  | .gap g => throw (gap g)
  | .verdict .faults => throw .fault
  | .verdict .fails => throw .deadlock
  | .verdict .holds => return ()

/-- Every parent in this trace was charged when discovered. Reserve
the failing value too, even if it occurs earlier in the trace. -/
private def failure (lim : ReachLimits) (q : Frontier) (parents : List V) (w : V)
    (kind : List V → Nat → ReachEvidence) (slot : Nat) : Except ReachStop ReachEvidence := do
  if parents.length ≥ lim.states then throw .states
  let left ← spend q.bytes (digits slot + digits (parents.length + 1)) .bytes
  let _ ← chargeValue 128 left w
  return kind (w :: parents) slot

/-- State duties precede the incoming edge. A fault is never a false slot.
Even a return to a known state has an incoming edge to check. -/
private def sift (c : RefineContext) (lim : ReachLimits) (parents : List V) (q : Frontier)
    (ws : List V) (source : Option Row) : Except ReachStop (Sum Proposal Frontier) := do
  let s := c.steps
  let mut acc := q
  for w in ws do
    let p := s.context.base
    let known := acc.seen.get? w
    if known.isNone then
      let ps := p.slots w
      if let some (.gap g) := ps.find? SourceSem.isGap then throw (gap g)
      if ps.any (· == .verdict .faults) then throw .fault
      if let some slot := SourceSem.firstIndex (· == .verdict .fails) 0 ps then
        -- A faulting transition takes priority over a false state. Even
        -- this last diagnostic must use the metered runner.
        let (_, rest) ← expand p lim acc w
        return .inl (.concrete (← failure lim rest parents w .state slot))
    if let v :: _ := parents then
      match s.judge ⟨v, w⟩ with
      | .gap g => throw (gap g)
      | .fault => throw .fault
      | .ok (some (.stepPropertyFault i)) => throw (.stepFault i)
      | .ok (some (.stepPropertyFalse i)) =>
        return .inl (.concrete (← failure lim acc parents w .edge i))
      | .ok none => pure ()
    -- Do not skip already seen targets. Record the first mismatch in
    -- source order but let a fault or gap in any other map veto it.
    let (missed, checked, rest) ← inspect c lim acc source known w
    acc := rest
    if let some k := missed then
      if parents.length ≥ lim.states then throw .states
      -- The checker diagnoses the final state's outgoing action even
      -- on a bad start. Bound that row before handing it the trace.
      let (row, rest) ← expand p lim acc w
      if row.isEmpty then emptyRow p w
      let bytes ← spend rest.bytes (digits k.position + digits k.index + digits (parents.length + 1)) .bytes
      let _ ← chargeValue 128 bytes w
      let f := if parents.isEmpty then RefineFailure.start k else RefineFailure.step k
      return .inl (.refinement (w :: parents) f)
    if known.isNone then
      if acc.seen.size ≥ lim.states then throw .states
      -- Tree node and leaf, plus the value in the tree and state vector.
      let left ← spend acc.bytes 2 .bytes
      let left ← chargeValue 128 left w
      let left ← chargeValue 128 left w
      acc := { acc with seen := acc.seen.insert w checked, pending := (w, parents) :: acc.pending, bytes := left }
  return .inr acc

private def balanced (xs : Array (V × Row)) : Nat → Nat → Nat → Except ReachStop Tree
  | 0, _, _ => .error .depth
  | d + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some (v, _) := xs[mid]? | throw .inconsistent
    return .node (← balanced xs d lo mid) v (← balanced xs d (mid + 1) hi)

-- Only a malformed interval can reach the defensive index check.
#guard match balanced #[] 1 0 1 with
  | .error .inconsistent => true
  | _ => false

private def finish (q : Frontier) : Except ReachStop ReachEvidence := do
  let xs := q.seen.toArray
  let t ← balanced xs 128 0 xs.size
  let entries := xs.toList
  return .closed t (entries.map Prod.fst) (entries.map (·.2.next))

private def layer (c : RefineContext) (lim : ReachLimits) (q : Frontier) :
    Except ReachStop (Sum Proposal Frontier) := do
  let s := c.steps
  let mut acc := { q with pending := [] }
  for (v, before) in q.pending.reverse do
    let (ws, rest) ← expand s.context.base lim acc v
    if ws.isEmpty then emptyRow s.context.base v
    let some source := rest.seen.get? v | throw .inconsistent
    let next := { rest with seen := rest.seen.insert v { source with next := ws } }
    match ← sift c lim (v :: before) next ws (some source) with
    | .inl e => return .inl e
    | .inr frontier => acc := frontier
  return .inr acc

/-- A nonempty breadth consumes at least one distinct state. -/
private def bfs (c : RefineContext) (lim : ReachLimits) : Nat → Frontier → Except ReachStop Proposal
  | 0, _ => .error .states
  | n + 1, q => do
    match ← layer c lim q with
    | .inl e => return e
    | .inr next =>
      if next.pending.isEmpty then return .concrete (← finish next)
      bfs c lim n next

/-- The caller selects requests and checks coverage. A concrete failure
is distinct from a mismatch, and neither is a decision. -/
def walk (c : RefineContext) (lim : ReachLimits) : Except ReachStop Proposal := do
  if !c.steps.context.constraints.isEmpty then throw .filters
  let p := c.steps.context.base
  if p.starts.isEmpty then throw .noStart
  if p.starts.length > lim.starts then throw .starts
  let fuel ← spend lim.fuel p.starts.length .fuel
  -- Outcome tag, final leaf, state and row counts.
  let bytes ← spend lim.bytes (2 + 2 * digits lim.states) .bytes
  let q : Frontier := { steps := lim.steps, bytes, fuel }
  match ← sift c lim [] q p.starts none with
  | .inl e => return e
  | .inr next => bfs c lim lim.states next

/-- Unfiltered, refinement-free fragment shared by the evidence producers.
Fuel pays for starts, action nodes and choice dispatch. Steps include
intermediate returns. Fanout bounds the branch count per transition. -/
def explore (c : RefineContext) (lim : ReachLimits) : Except ReachStop ReachEvidence := do
  if !c.standings.isEmpty || !c.refined.isEmpty then throw .refinements
  match ← walk c lim with
  | .concrete e => return e
  | .refinement .. => throw .inconsistent

end BoundedReach
end F0.V11.Compiled

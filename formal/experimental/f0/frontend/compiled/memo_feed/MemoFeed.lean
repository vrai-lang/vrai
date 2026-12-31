import V11PastCert
import Std.Data.TreeMap

/-! Untrusted evidence production for one nonfair history or deadline.
The caller supplies the shared closed state set. This module neither
explores the state space nor authorizes any answer. -/

namespace F0.V11.Compiled.MemoFeed

abbrev Candidate := Sum Kept (Loop V × Miss)

structure Budget where
  pairs : Nat
  path : Nat
  avoid : Nat
  work : Nat

inductive Stop where
  | unsupported | cover | fault | gap | invalid
  | exhausted (phase : String)
  deriving Repr, DecidableEq

private abbrev Job := StateT Nat (Except Stop)
private abbrev Table (α : Type) := Std.TreeMap V α V.cmp
private abbrev Rows := Table (List V)

/-- One shared counter across all phases. The separate limits bound
distinct product entries, states on a path and positions in the avoiding suffix. -/
private def spend (phase : String) (cost : Nat := 1) : Job Unit := do
  let n ← get
  if n < cost then throw (.exhausted phase)
  set (n - cost)

-- Index the supplied rows once. Check every atom before using Boolean
-- reads, which would otherwise default to false on a fault or a gap.
private def indexRows (p : Program) (j : JudgedP) (tree : Tree) (states : List V) : Job Rows := do
  if p.starts.isEmpty || tree.count != states.length then throw .cover
  for v in p.starts do
    spend "starts"
    unless tree.has v do throw .cover
  let mut rows : Rows := ∅
  for v in states do
    spend "states"
    if rows.contains v || !tree.has v then throw .cover
    for i in j.form.atoms do
      spend "atoms"
      match j.truth i v with
      | .fault => throw .fault
      | .gap _ => throw .gap
      | .ok _ => pure ()
    match p.look v with
    | .gap _ => throw .gap
    | .fault | .ok (_, some .stepFault) | .ok (_, some (.predicateFault _)) => throw .fault
    | .ok (_, some _) => throw .cover
    | .ok (ws, none) =>
      for w in ws do
        spend "edges"
        unless tree.has w do throw .cover
      rows := rows.insert v ws
  return rows

-- The input table has already been charged once per inserted row.
private def balanced {α} (xs : Array (V × α)) : Nat → Nat → Nat → Job (Map α)
  | 0, _, _ => throw .invalid
  | fuel + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some (v, a) := xs[mid]? | throw .invalid
    let l ← balanced xs fuel lo mid
    let r ← balanced xs fuel (mid + 1) hi
    return .node l v a r

private def emit {α} (m : Table α) : Job (Map α) := do
  spend "certificate" m.size
  balanced m.toList.toArray (m.size + 1) 0 m.size

private structure Visit where
  state : V
  memo : Memo
  parent : Option Nat
  depth : Nat

private structure Product where
  queue : Array Visit := #[]
  buckets : Table (List Memo) := ∅

private def insert (lim : Budget) (s : Product) (x : Visit) : Job Product := do
  let ms := s.buckets.getD x.state []
  for m in ms do
    spend "compare"
    if x.memo.same m then return s
  if s.queue.size ≥ lim.pairs then throw (.exhausted "pairs")
  if x.depth > lim.path then throw (.exhausted "path")
  return ⟨s.queue.push x, s.buckets.insert x.state (x.memo :: ms)⟩

-- Parents are product indices. Repeated states on the way to the first
-- failing position must survive even when the final state can stutter.
private def unwind (xs : Array Visit) : Nat → Option Nat → List V → Job (List V)
  | _, none, acc => pure acc
  | 0, some _, _ => throw (.exhausted "path")
  | fuel + 1, some i, acc => do
    spend "predecessors"
    let some x := xs[i]? | throw .invalid
    unwind xs fuel x.parent (x.state :: acc)

private def visits (lim : Budget) (rows : Rows) (j : JudgedP) (f : Past Nat) :
    Nat → Nat → Product → Job Candidate
  | 0, _, _ => throw (.exhausted "pairs")
  | fuel + 1, i, s => do
    let some x := s.queue[i]? | return .inl (.past (← emit s.buckets))
    if !x.memo.now then
      let stem ← unwind s.queue (lim.path - 1) x.parent []
      return .inr (⟨stem, x.state, []⟩, ⟨stem.length, 0⟩)
    let some ws := rows.get? x.state | throw .cover
    spend "stutter"
    let stay := f.next (j.reads · x.state) true x.memo
    let mut next ← insert lim s ⟨x.state, stay, some i, x.depth + 1⟩
    for w in ws do
      spend "product"
      let m := f.next (j.reads · w) (x.state.same w) x.memo
      next ← insert lim next ⟨w, m, some i, x.depth + 1⟩
    visits lim rows j f fuel (i + 1) next

private def history (lim : Budget) (p : Program) (rows : Rows) (j : JudgedP)
    (f : Past Nat) : Job Candidate := do
  let mut s : Product := {}
  for v in p.starts do
    spend "product"
    s ← insert lim s ⟨v, f.first (j.reads · v), none, 1⟩
  visits lim rows j f (lim.pairs + 1) 0 s

/-! A finite rank is the maximum number of changes still needed to reach
the goal. A non-goal without a changing successor must stay unranked. -/

private def rankAt (left : Table Nat) (v : V) (ws : List V) : Job (Option Nat) := do
  let mut bound := 0
  for w in ws do
    spend "rank edges"
    if !w.same v then
      let some n := left.get? w | return none
      bound := max bound (n + 1)
  return if bound == 0 then none else some bound

private def ranks (states : List V) (rows : Rows) :
    Nat → Table Nat → Job (Table Nat)
  | 0, _ => throw .invalid
  | fuel + 1, known => do
    let mut left := known
    for v in states do
      spend "ranks"
      if !left.contains v then
        let some ws := rows.get? v | throw .cover
        if let some n ← rankAt left v ws then
          left := left.insert v n
    if left.size == known.size then return left
    ranks states rows fuel left

-- A route shares its suffix with another row of the supplied cover.
-- Propagate backwards to a start, without exploring a second state graph
-- or making a copy of every path from the starts.
private structure Route where
  stem : List V
  trigger : V
  length : Nat

private def routeFrom (lim : Budget) (routes : Table Route) (v : V) (ws : List V) :
    Job (Option Route) := do
  for w in ws do
    spend "predecessor edges"
    if let some r := routes.get? w then
      if r.length ≥ lim.path then throw (.exhausted "path")
      return some ⟨v :: r.stem, r.trigger, r.length + 1⟩
  return none

private def toTrigger (lim : Budget) (starts states : List V) (rows : Rows) :
    Nat → Table Route → Job Route
  | 0, _ => throw .cover
  | fuel + 1, known => do
    for v in starts do
      spend "predecessor starts"
      if let some r := known.get? v then return r
    let mut routes := known
    for v in states do
      spend "predecessors"
      if !routes.contains v then
        let some ws := rows.get? v | throw .cover
        if let some r ← routeFrom lim routes v ws then
          routes := routes.insert v r
    if routes.size == known.size then throw .cover
    toTrigger lim starts states rows fuel routes

-- Until the deadline expires, choose a changing successor that cannot
-- guarantee the remaining bound. Afterwards only continuation matters.
private def pickChange (left : Table Nat) (remaining : Nat) (v : V) (ws : List V) :
    Job (Option V) := do
  let mut enabled := false
  for w in ws do
    spend "avoid edges"
    if !w.same v then
      enabled := true
      if remaining == 0 then return some w
      match left.get? w with
      | none => return some w
      | some n => if n ≥ remaining then return some w
  if enabled then throw .invalid
  return none

private def closeLoop (r : Route) (xs : Array V) (back far : Nat) : Job Candidate := do
  let some head := xs[back]? | throw .invalid
  spend "lasso" (r.length - 1 + xs.size)
  let path := xs.toList
  let l : Loop V := ⟨r.stem ++ path.take back, head, path.drop (back + 1)⟩
  return .inr (l, ⟨r.stem.length, far⟩)

/-- Only the suffix starting at the trigger is eligible for cycle detection.
An earlier visit may have seen the goal. A parked state contributes no change. -/
private def avoid (lim : Budget) (rows : Rows) (left : Table Nat) (r : Route) (k : Nat) :
    Nat → V → Array V → Table Nat → Job Candidate
  | 0, _, _, _ => throw (.exhausted "avoid")
  | fuel + 1, v, xs, seen => do
    spend "avoid"
    if r.length + xs.size > lim.path then throw (.exhausted "path")
    let some ws := rows.get? v | throw .cover
    let i := xs.size
    let path := xs.push v
    let visited := seen.insert v i
    let some w ← pickChange left (k - i) v ws | return ← closeLoop r path i (min (k + 1) i)
    if let some back := visited.get? w then
      return ← closeLoop r path back (min (k + 1) (i + 1))
    avoid lim rows left r k fuel w path visited

private def deadline (lim : Budget) (p : Program) (states : List V) (rows : Rows)
    (k : Nat) (trigger goal : V → Bool) : Job Candidate := do
  let mut goals : Table Nat := ∅
  for v in states do
    spend "goals"
    if goal v then goals := goals.insert v 0
  spend "order" states.length
  let order := states.reverse
  let left ← ranks order rows (states.length + 1) goals
  let mut late : Table Route := ∅
  for v in states do
    spend "triggers"
    if trigger v && !(left.get? v).any (fun n => Nat.ble n k) then
      if lim.path == 0 then throw (.exhausted "path")
      late := late.insert v ⟨[], v, 1⟩
  if late.isEmpty then return .inl (.due ⟨k, ← emit left⟩)
  let r ← toTrigger lim p.starts order rows (states.length + 1) late
  avoid lim rows left r k lim.avoid r.trigger #[] ∅

private def propose (lim : Budget) (c : PastContext) (closed : Tree × List V) : Job Candidate := do
  unless c.older.fairness.clauses.isEmpty && c.older.refined.steps.context.constraints.isEmpty &&
      c.older.refined.steps.properties.isEmpty && c.older.refined.standings.isEmpty do
    throw .unsupported
  let [(k, _)] := c.older.standings | throw .unsupported
  let [j] := c.judged | throw .unsupported
  unless k = j.at_ do throw .unsupported
  let rows ← indexRows c.base j closed.1 closed.2
  match j.form with
  | .always f => history lim c.base rows j f
  | .within bound a b =>
    unless a.still && b.still do throw .unsupported
    deadline lim c.base closed.2 rows bound (fun v => a.now (j.reads · v)) (fun v => b.now (j.reads · v))

/-- The result belongs to the singleton judgment in `c`. The caller must
check it against the original graph and occurrence before using it. -/
def supply (lim : Budget) (c : PastContext) (closed : Tree × List V) : Except Stop Candidate :=
  (propose lim c closed).run' lim.work

end F0.V11.Compiled.MemoFeed

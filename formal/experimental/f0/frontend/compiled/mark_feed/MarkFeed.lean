import V11BranchCert
import Std.Data.TreeMap

/-! Untrusted evidence for one branching property on a supplied closed cover.
The consumer must check the tree, marks and optional refutation together
against the original request. No state exploration or source decoding here. -/

namespace F0.V11.Compiled.MarkFeed

abbrev Candidate := Tree × Marks × Option Failing

structure Budget where
  passes : Nat  -- synchronous rounds per ranked operator
  path : Nat    -- states, including the initial one
  depth : Nat   -- formula nodes along a branch
  work : Nat    -- shared across every operator and witness

inductive Stop where
  | unsupported | cover | stateFailure | fault | gap | timeout | invalid
  | exhausted (phase : String)
  deriving Repr, DecidableEq

/-- V11 signals evaluation fuel exhaustion separately from a missing
operation. An external process timeout supplies no candidate at all. -/
def Stop.ofGap : SourceSem.Gap → Stop
  | .fuel => .timeout
  | _ => .gap

private abbrev Job := StateT Nat (Except Stop)
private abbrev Table (α : Type) := Std.TreeMap V α V.cmp
private abbrev Rows := Table (List V)
private abbrev Truth := Table Unit

-- Work counts visits to nodes, states, edges and witness positions.
-- A table operation, comparison or fuel-bounded V11 evaluation is primitive.
private def spend (phase : String) (cost : Nat := 1) : Job Unit := do
  let n ← get
  if n < cost then throw (.exhausted phase)
  set (n - cost)

-- Strict order, inclusion and equal cardinality make the tree and row
-- index interchangeable even if the caller supplies the list out of order.
private def validate (rows : Rows) : Tree → Option V → Option V → Job Nat
  | .leaf, _, _ => pure 0
  | .node l v r, lo, hi => do
    spend "tree"
    unless rows.contains v do throw .cover
    if lo.any (fun w => V.cmp w v != .lt) || hi.any (fun w => V.cmp v w != .lt) then throw .cover
    let a ← validate rows l lo (some v)
    let b ← validate rows r (some v) hi
    return a + 1 + b

private def indexRows (p : Program) (t : Tree) (vs : List V) : Job Rows := do
  if p.starts.isEmpty then throw .cover
  let mut rows : Rows := ∅
  for v in vs do
    spend "states"
    if rows.contains v then throw .cover
    match p.look v with
    | .gap g => throw (Stop.ofGap g)
    | .fault | .ok (_, some .stepFault) | .ok (_, some (.predicateFault _)) => throw .fault
    | .ok (_, some _) => throw .stateFailure
    | .ok (ws, none) => rows := rows.insert v ws
  unless (← validate rows t none none) == rows.size do throw .cover
  for v in p.starts do
    spend "initial coverage"
    unless rows.contains v do throw .cover
  for v in vs do
    spend "closure"
    let some ws := rows.get? v | throw .cover
    for w in ws do
      spend "successors"
      unless rows.contains w do throw .cover
  return rows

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

-- The first round in which any successor is known gives the shortest
-- distance. Waiting for every changing successor gives the slowest.
-- No changing successor at a non-goal means waiting there forever.
private def ready (forced : Bool) (known : Table Nat) (v : V) (ws : List V) : Job Bool := do
  let mut changes := false
  for w in ws do
    spend "rank edges"
    if !w.same v then
      changes := true
      if known.contains w then
        unless forced do return true
      else if forced then return false
  return forced && changes

private def grow (rows : Rows) (vs : List V) (forced : Bool) :
    Nat → Nat → Table Nat → Job (Table Nat)
  | 0, _, _ => throw (.exhausted "passes")
  | fuel + 1, n, known => do
    spend "round"
    let mut next := known
    for v in vs do
      spend "rank states"
      unless known.contains v do
        let some ws := rows.get? v | throw .cover
        if ← ready forced known v ws then next := next.insert v n
    if next.size == known.size || next.size == rows.size then return next
    grow rows vs forced fuel (n + 1) next

private def tabulate (vs : List V) (test : V → Job Bool) : Job Truth := do
  let mut yes : Truth := ∅
  for v in vs do
    spend "values"
    if ← test v then yes := yes.insert v ()
  return yes

-- Negating both the target and the answer gives alwaysBranch from
-- possibly, and potentiallyAlways from inevitably.
private def ranked (lim : Budget) (rows : Rows) (vs : List V) (forced negate : Bool)
    (bound : Option Nat) (sub : Marks × Truth) : Job (Marks × Truth) := do
  let mut goals : Table Nat := ∅
  for v in vs do
    spend "goals"
    if sub.2.contains v != negate then goals := goals.insert v 0
  let ranks ← grow rows vs forced lim.passes 1 goals
  let yes ← tabulate vs fun v => do
    let reaches := (ranks.get? v).any fun n => bound.all (Nat.ble n ·)
    return reaches != negate
  return (.ranked (← emit ranks) sub.1, yes)

private def combine (vs : List V) (op : Bool → Bool → Bool) (a b : Marks × Truth) :
    Job (Marks × Truth) := do
  let yes ← tabulate vs fun v => pure (op (a.2.contains v) (b.2.contains v))
  return (.two a.1 b.1, yes)

-- Tabulate each subformula once on the entire cover. In particular,
-- a false left operand cannot hide a fault in the right operand.
private def marksOf (lim : Budget) (rows : Rows) (vs : List V) (j : JudgedW) :
    Nat → Branch Nat → Job (Marks × Truth)
  | 0, _ => throw (.exhausted "depth")
  | depth + 1, form => do
    spend "formula"
    let sub := marksOf lim rows vs j depth
    match form with
    | .atom i =>
      let yes ← tabulate vs fun v => do
        match j.truth i v with
        | .ok b => return b
        | .fault => throw .fault
        | .gap g => throw (Stop.ofGap g)
      return (.leaf, yes)
    | .not f =>
      let (m, a) ← sub f
      return (m, ← tabulate vs fun v => pure (!a.contains v))
    | .possiblyNext f =>
      let (m, a) ← sub f
      let yes ← tabulate vs fun v => do
        let some ws := rows.get? v | throw .cover
        for w in ws do
          spend "next edges"
          if !w.same v && a.contains w then return true
        return false
      return (m, yes)
    | .and f g => combine vs (· && ·) (← sub f) (← sub g)
    | .or f g => combine vs (· || ·) (← sub f) (← sub g)
    | .implies f g => combine vs (fun a b => !a || b) (← sub f) (← sub g)
    | .possibly f => ranked lim rows vs false false none (← sub f)
    | .alwaysBranch f => ranked lim rows vs false true none (← sub f)
    | .inevitably f => ranked lim rows vs true false none (← sub f)
    | .potentiallyAlways f => ranked lim rows vs true true none (← sub f)
    | .possiblyWithin k f => ranked lim rows vs false false (some k) (← sub f)
    | .alwaysWithin k f => ranked lim rows vs false true (some k) (← sub f)
    | .inevitablyWithin k f => ranked lim rows vs true false (some k) (← sub f)

-- Follow exact rank decrements. For safety go all the way to rank zero.
-- For a missed deadline stop after k changes, strictly before the goal.
private def descend (rows : Rows) (r : Map Nat) :
    Nat → Nat → V → List V → Job Failing
  | 0, _, _, _ => throw (.exhausted "path")
  | fuel + 1, left, v, back => do
    spend "path states"
    if left == 0 then return .path (v :: back)
    let some n := r.find v | throw .invalid
    let some ws := rows.get? v | throw .cover
    for w in ws do
      spend "path edges"
      if let some k := r.find w then
        if k + 1 == n then return ← descend rows r fuel (left - 1) w (v :: back)
    throw .invalid

private def showing (lim : Budget) (rows : Rows) (form : Branch Nat) (m : Marks) (v : V) :
    Job Failing := do
  if lim.path == 0 then throw (.exhausted "path")
  match form, m with
  | .alwaysBranch _, .ranked r _ | .alwaysWithin _ _, .ranked r _ =>
    let some n := r.find v | throw .invalid
    descend rows r lim.path n v []
  | .inevitablyWithin k _, .ranked r _ =>
    if let some n := r.find v then
      if n ≤ k then throw .invalid
      return ← descend rows r lim.path k v []
    return .start v
  -- A completed forces fixed point already certifies the failing start
  -- for an avoiding cycle or dead end. No run payload is required.
  | _, _ => return .start v

private def propose (lim : Budget) (c : BranchContext) (closed : Tree × List V) : Job Candidate := do
  let old := c.older.older
  unless old.fairness.clauses.isEmpty && old.refined.steps.context.constraints.isEmpty &&
      old.refined.steps.properties.isEmpty && old.refined.standings.isEmpty do throw .unsupported
  let [(k, _)] := old.standings | throw .unsupported
  let [j] := c.judged | throw .unsupported
  unless k = j.at_ do throw .unsupported
  let rows ← indexRows c.base closed.1 closed.2
  let (m, yes) ← marksOf lim rows closed.2 j lim.depth j.form
  for v in c.base.starts do
    spend "judgment"
    unless yes.contains v do
      return (closed.1, m, some (← showing lim rows j.form m v))
  return (closed.1, m, none)

/-- Evidence only. Replay both outcomes with the original reader and
the same closed tree before issuing any answer. -/
def supply (lim : Budget) (c : BranchContext) (closed : Tree × List V) : Except Stop Candidate :=
  (propose lim c closed).run' lim.work

end F0.V11.Compiled.MarkFeed

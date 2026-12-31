import V11BehaviorCert
import Std.Data.TreeMap
import Std.Data.HashSet

/-! Untrusted search on a supplied closed cover. The product and the bare
fairness graph use the same exploration, decomposition and lasso routines.
Neither this module nor the controls belong to the certificate imports. -/

namespace F0.V11.Compiled.ProductFeed

abbrev Candidate := Sum Proof (Loop V)

structure Budget where
  vectors : Nat := 4096
  nodes : Nat := 4096
  arcs : Nat := 4096
  work : Nat := 1000000
  pieces : Nat := 4096
  bytes : Nat := 65536
  units : Nat := 32768

inductive Stop where
  | exhausted (phase : String)
  | cover | fault | gap | unsupported | continuation | incomplete | missingView
  deriving DecidableEq, Repr

private abbrev Job := StateT Budget (Except Stop)
private abbrev Table (α : Type) := Std.TreeMap V α V.cmp
private abbrev SetN := Std.HashSet Nat

private def spend (cost : Nat := 1) : Job Unit := do
  let b ← get
  if b.work < cost then throw (.exhausted "work")
  set { b with work := b.work - cost }

private def piece : Job Unit := do
  let b ← get
  if b.pieces == 0 then throw (.exhausted "pieces")
  set { b with pieces := b.pieces - 1 }

/-! Size only. Reserve the octets and vector allocation units consumed by
the temporal decoders. No bytes are produced. -/

private def reserve (bytes : Nat) (extra : Nat := 0) : Job Unit := do
  let b ← get
  if b.bytes < bytes then throw (.exhausted "bytes")
  if b.units < bytes + extra then throw (.exhausted "units")
  set { b with bytes := b.bytes - bytes, units := b.units - (bytes + extra) }

private def number (n : Nat) : Job Unit := do
  let digits := n.log2 / 7 + 1
  if digits > 37 then throw (.exhausted "digits")
  reserve digits

private def lengthOf (n : Nat) : Job Unit := do
  if n > 4096 then throw (.exhausted "length")
  number n
  reserve 0 (2 * n)

private def valueSize : Nat → V → Job Unit
  | 0, _ => throw (.exhausted "value depth")
  | _ + 1, .bool _ => reserve 1
  | _ + 1, .int (.ofNat n) | _ + 1, .int (.negSucc n) => do reserve 1; number n
  | d + 1, .con tag vs => do
    reserve 1
    number tag
    lengthOf vs.length
    for v in vs do valueSize d v
  | d + 1, .list vs => do
    reserve 1
    lengthOf vs.length
    for v in vs do valueSize d v

private def coverSize : Nat → Tree → Job Unit
  | 0, _ => throw (.exhausted "tree depth")
  | _ + 1, .leaf => reserve 1
  | d + 1, .node l v r => do
    reserve 1
    coverSize d l
    valueSize 64 v
    coverSize d r

private def balanced {α} (xs : Array (V × α)) : Nat → Nat → Nat → Job (Map α)
  | 0, _, _ => throw (.exhausted "map depth")
  | d + 1, lo, hi => do
    if lo ≥ hi then return .leaf
    let mid := (lo + hi) / 2
    let some (v, y) := xs[mid]? | throw .incomplete
    let l ← balanced xs d lo mid
    let r ← balanced xs d (mid + 1) hi
    return .node l v y r

private def emit {α} (m : Table α) : Job (Map α) := do
  spend m.size
  reserve (2 * m.size + 1)
  balanced m.toList.toArray 64 0 m.size

private abbrev Rows := Table (List V)

-- Bound even the initial inspection of the supplied cover.
private def countRows : Nat → Tree → Job Nat
  | 0, _ => throw (.exhausted "tree depth")
  | _ + 1, .leaf => return 0
  | d + 1, .node l _ r => do
    spend
    return (← countRows d l) + 1 + (← countRows d r)

-- Evaluate the supplied rows, never discover or enqueue model states.
private def indexRows (c : TemporalContext) (j : JudgedT) (t : Tree) (vs : List V) : Job Rows := do
  let count ← countRows 64 t
  if c.base.starts.isEmpty || count != vs.length then throw .cover
  let atoms := j.form.atoms
  for v in c.base.starts do
    spend
    unless t.has v do throw .cover
  let mut rows : Rows := ∅
  for v in vs do
    spend
    if rows.contains v || !t.has v then throw .cover
    for i in atoms do
      spend
      match j.truth i v with
      | .fault => throw .fault
      | .gap _ => throw .gap
      | .ok _ => pure ()
    for a in c.fairness.clauses do
      spend
      match c.fairness.changes a v with
      | .fault => throw .fault
      | .gap _ => throw .gap
      | .ok _ => pure ()
    match c.base.look v with
    | .fault | .ok (_, some .stepFault) | .ok (_, some (.predicateFault _)) => throw .fault
    | .gap _ => throw .gap
    | .ok (_, some _) => throw .cover
    | .ok (ws, none) =>
      for w in ws do
        spend
        unless t.has w do throw .cover
      rows := rows.insert v (v :: ws)
  return rows

-- Check the exponent before forming even the cardinality. Share one
-- enumeration within a product, charging each scan separately.
private def guesses (width : Nat) : Job (List (List Bool)) := do
  let b ← get
  if b.vectors == 0 || width > b.vectors.log2 then throw (.exhausted "vectors")
  let count := 2 ^ width
  spend (count * (width + 1))
  modify fun s => { s with vectors := s.vectors - count }
  return vectors width

private structure Net where
  nodes : Array (V × List Bool) := #[]
  index : Table (List (List Bool × Nat)) := ∅
  edges : List Arc := []

private def intern (n : Net) (v : V) (bs : List Bool) : Job (Net × Nat) := do
  let rows := n.index.getD v []
  for (cs, i) in rows do
    spend (bs.length + 1)
    if cs == bs then return (n, i)
  let b ← get
  if b.nodes == 0 then throw (.exhausted "nodes")
  set { b with nodes := b.nodes - 1 }
  let i := n.nodes.size
  return ({ n with nodes := n.nodes.push (v, bs), index := n.index.insert v ((bs,i) :: rows) }, i)

private def expand (x : Product) (rows : Rows) (gs : List (List Bool)) :
    Nat → Nat → Net → Job Net
  | 0, _, _ => throw .incomplete
  | fuel + 1, i, n => do
    let some (v, bs) := n.nodes[i]? | return { n with edges := n.edges.reverse }
    let some ws := rows.get? v | throw .cover
    let mut net := n
    for w in ws do
      spend (gs.length * (1 + x.bodies.length))
      for cs in gs do
        if carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs then
          let b ← get
          if b.arcs == 0 then throw (.exhausted "arcs")
          set { b with arcs := b.arcs - 1 }
          spend (x.bodies.length + 2 * x.context.fairness.clauses.length)
          let (next, dst) ← intern net w cs
          net := { next with edges := ⟨i, dst, x.marks v bs w⟩ :: next.edges }
    expand x rows gs fuel (i + 1) net

private def buildNet (x : Product) (rows : Rows) (starts : List V) (f : Option Plain) :
    Job (Net × List Nat) := do
  let cap := (← get).nodes
  let gs ← guesses x.bodies.length
  let mut n : Net := {}
  for v in starts do
    spend (gs.length * (1 + x.bodies.length))
    for bs in gs do
      if viable (x.values · v) x.bodies bs && !(f.any fun p => p.value (x.values · v) x.bodies bs) then
        let (next, _) ← intern n v bs
        n := next
  spend n.nodes.size
  let begins := List.range n.nodes.size
  return (← expand x rows gs (cap + 1) 0 n, begins)

/-! Split into a closed low side and its complement. Forward reachability
from a pivot gives a closed set. If it covers everything, use the complement
of backward reachability instead. If both cover everything this is one SCC. -/

private def reach (arcs : List Arc) (back : Bool) : Nat → SetN → Job SetN
  | 0, _ => throw .incomplete
  | fuel + 1, known => do
    let mut seen := known
    for a in arcs do
      spend
      let (u, v) := if back then (a.dst, a.src) else (a.src, a.dst)
      if seen.contains u then seen := seen.insert v
    if seen.size == known.size then return seen
    reach arcs back fuel seen

private structure Parts where
  order : List Nat
  dead : F0.V11.Empty
  fair : List (List Arc)

private def solve (cs : List Cond) :
    Nat → Nat → List Nat → List Arc → Job Parts
  | 0, _, _, _ => throw (.exhausted "empty depth")
  | depth + 1, offset, ns, arcs => do
    piece
    spend (ns.length + arcs.length + 1)
    if arcs.isEmpty then return ⟨ns, .done, []⟩
    let some pivot := ns[ns.length / 2]? | throw .incomplete
    let seed := (∅ : SetN).insert pivot
    let forward ← reach arcs false (ns.length + 1) seed
    let reverseSide := forward.size == ns.length
    let side ← if reverseSide then reach arcs true (ns.length + 1) seed else pure forward
    if side.size < ns.length then
      let low := fun v => side.contains v != reverseSide
      spend (ns.length + 2 * arcs.length)
      let (below, above) := ns.partition low
      let cut := offset + below.length
      let a ← solve cs depth offset below (arcs.filter fun e => low e.src)
      let b ← solve cs depth cut above (arcs.filter fun e => !low e.dst)
      spend (a.order.length + a.fair.length)
      return ⟨a.order ++ b.order, .split cut a.dead b.dead, a.fair ++ b.fair⟩
    -- A mark lookup scans up to two marks per condition. A strong
    -- test can require two passes and a third to filter the idle arcs.
    let pass := arcs.length * (1 + 2 * cs.length)
    for cond in cs do
      spend (pass + 1)
      match cond with
      | .often mark =>
        unless arcs.any (·.has mark) do return ⟨ns, .often mark, []⟩
      | .strong idle took =>
        spend pass
        if !arcs.any (·.has took) && !arcs.all (·.has idle) then
          spend pass
          let sub ← solve cs depth offset ns (arcs.filter (·.has idle))
          return { sub with dead := .strong idle took sub.dead }
    return ⟨ns, .done, [arcs]⟩

private def decompose (x : Product) (n : Net) : Job Parts := do
  spend (n.nodes.size + x.context.fairness.clauses.length + x.bodies.length)
  solve x.conds 64 0 (List.range n.nodes.size) n.edges

/-! Paths within the product. A pass either adds a predecessor or stops.
The suffix lists share tails. -/

private def route (n : Net) (arcs : List Arc) (starts : List Nat) (goal : Nat → Bool) :
    Job (List Nat) := do
  let mut paths : Std.HashMap Nat (List Nat) := ∅
  for i in starts do
    spend
    if goal i then return [i]
    paths := paths.insert i [i]
  for _ in [:n.nodes.size] do
    let size := paths.size
    for a in arcs do
      spend
      if !paths.contains a.dst then
        if let some path := paths.get? a.src then
          let next := a.dst :: path
          if goal a.dst then
            spend next.length
            return next.reverse
          paths := paths.insert a.dst next
    if paths.size == size then break
  throw .incomplete

private def appendPath (n : Net) (xs : Array V) (path : List Nat) : Job (Array V) := do
  let mut out := xs
  for i in path do
    spend
    if out.size ≥ 4096 then throw (.exhausted "length")
    let some (v, _) := n.nodes[i]? | throw .incomplete
    valueSize 64 v
    reserve 0 2
    out := out.push v
  return out

-- Charge each provisional walk before growing it. Release only scratch
-- space (never work) before debiting the final Way or shortened Loop.
private def scratch {α} (job : Job α) : Job α := do
  let before ← get
  let result ← job
  modify fun after => { after with bytes := before.bytes, units := before.units }
  return result

private def tour (n : Net) (cs : List Cond) (arcs : List Arc) (h : Nat) : Job (Loop V) := do
  let mut walk := #[]
  let mut pos := h
  let pass := arcs.length * (1 + 2 * cs.length)
  for cond in cs do
    spend (pass + 1)
    let mark := match cond with | .often i => i | .strong _ t => t
    if let some a := arcs.find? (·.has mark) then
      walk ← appendPath n walk (← route n arcs [pos] (· == a.src))
      pos := a.dst
  if walk.isEmpty then
    spend arcs.length
    let some a := arcs.find? (·.src == h) | throw .incomplete
    walk ← appendPath n walk [h]
    pos := a.dst
  let endPath ← route n arcs [pos] (· == h)
  walk ← appendPath n walk endPath.dropLast
  let head :: tail := walk.toList | throw .incomplete
  return ⟨[], head, tail⟩

-- Try earlier entry and single deletions lazily. Never drop a state
-- unless the shorter lasso still violates the original property fairly.
private def shrink (good : Loop V → Bool) (perState : Nat) : Nat → Loop V → Job (Loop V)
  | 0, _ => throw .incomplete
  | fuel + 1, l => do
    let size := l.stem.length + 1 + l.tail.length
    spend size
    match l.stem.reverse, l.cycle.reverse with
    | v :: vs, w :: ws =>
      if v.same w then return ← shrink good perState fuel ⟨vs.reverse, w, ws.reverse⟩
    | _, _ => pure ()
    for i in [:size] do
      spend (size * perState)
      if i < l.stem.length then
        let next := { l with stem := l.stem.eraseIdx i }
        if good next then return ← shrink good perState fuel next
      else if let h :: t := l.cycle.eraseIdx (i - l.stem.length) then
        let next : Loop V := ⟨l.stem, h, t⟩
        if good next then return ← shrink good perState fuel next
    return l

private def counterexample (x : Product) (n : Net) (begins : List Nat) (arcs : List Arc)
    (j : JudgedT) : Job (Loop V) := do
  spend arcs.length
  let inside := Std.HashSet.ofList (arcs.map (·.src))
  let path ← route n n.edges begins inside.contains
  let some h := path.getLast? | throw .incomplete
  let cycle ← tour n x.conds arcs h
  let stem ← appendPath n #[] path.dropLast
  let l := { cycle with stem := stem.toList }
  let size := stem.size + 1 + l.tail.length
  if size > 4096 then throw (.exhausted "length")
  let perState := 1 + j.form.atoms.length + x.context.fairness.clauses.length
  spend (size * perState)
  unless x.context.refutes j l do throw .incomplete
  shrink (x.context.refutes j) perState (2 * size + 1) l

private def waySize (v : V) (w : Way) : Job Unit := do
  valueSize 64 v
  reserve 1
  match w with
  | .step k to => number k; valueSize 64 to
  | .loop l =>
    lengthOf l.stem.length
    valueSize 64 l.head
    lengthOf l.tail.length
    for u in l.tail do valueSize 64 u

private def ways (c : TemporalContext) (rows : Rows) (vs : List V) : Job (Map Way) := do
  let x := c.bare
  let (n, _) ← buildNet x rows vs none
  let parts ← decompose x n
  let mut m : Table Way := ∅
  for arcs in parts.fair do
    let a :: _ := arcs | throw .incomplete
    let l ← scratch (tour n x.conds arcs a.src)
    waySize l.head (.loop l)
    m := m.insert l.head (.loop l)
  for _ in [:vs.length] do
    let size := m.size
    for v in vs do
      spend
      if !m.contains v then
        let some ws := rows.get? v | throw .cover
        for w in ws do
          spend
          if let some next := m.get? w then
            let y := Way.step (next.left + 1) w
            waySize v y
            m := m.insert v y
            break
    if m.size == size then break
  if m.size != vs.length then throw .continuation
  emit m

private def emptySize : F0.V11.Empty → Job Unit
  | .done => reserve 1
  | .often i => do reserve 1; number i
  | .strong i t sub => do reserve 1; number i; number t; emptySize sub
  | .split cut a b => do reserve 1; number cut; emptySize a; emptySize b

-- Renumber in the low-to-high order required by Empty.split, then emit
-- outgoing arcs in Map.toList order. Each original row retains all
-- successor guesses, including duplicates, in evaluator order.
private def finish (n : Net) (parts : Parts) (ws : Map Way) : Job Proof := do
  emptySize parts.dead
  spend (n.nodes.size + n.edges.length)
  let order := parts.order.toArray
  if order.size != n.nodes.size then throw .incomplete
  let mut ids : Std.HashMap Nat Nat := ∅
  let mut buckets : Table (List (List Bool × Nat)) := ∅
  for old in order do
    let some (v, bs) := n.nodes[old]? | throw .incomplete
    if ids.contains old then throw .incomplete
    let i := ids.size
    if !buckets.contains v then valueSize 64 v
    lengthOf bs.length
    reserve bs.length
    number i
    buckets := buckets.insert v ((bs, i) :: buckets.getD v [])
    ids := ids.insert old i
  for (_, entries) in buckets.toList do lengthOf entries.length
  let nodes ← emit buckets
  lengthOf n.edges.length
  let mut outgoing : Std.HashMap Nat (List Arc) := ∅
  for a in n.edges.reverse do
    let some src := ids.get? a.src | throw .incomplete
    let some dst := ids.get? a.dst | throw .incomplete
    number src
    number dst
    lengthOf a.marks.length
    for mark in a.marks do number mark
    outgoing := outgoing.insert src (⟨src, dst, a.marks⟩ :: outgoing.getD src [])
  let mut arcs := #[]
  for (_, entries) in nodes.toList do
    for (_, i) in entries do
      for a in outgoing.getD i [] do
        spend
        arcs := arcs.push a
  if arcs.size != n.edges.length then throw .incomplete
  return ⟨ws, nodes, arcs.toList, parts.dead⟩

private def loopSize (k : Occurrence) (l : Loop V) : Job Unit := do
  reserve 1
  number k.position
  number k.index
  lengthOf (l.stem.length + 1 + l.tail.length)
  for v in l.states do valueSize 64 v
  number l.stem.length

private def search (c : TemporalContext) (j : JudgedT) (closed : Tree × List V) :
    Job Candidate := do
  let rows ← indexRows c j closed.1 closed.2
  let x := c.product j
  let (n, begins) ← buildNet x rows c.base.starts (some j.form.plain)
  let parts ← decompose x n
  match parts.fair with
  | arcs :: _ =>
    let l ← scratch (counterexample x n begins arcs j)
    loopSize j.at_ l
    return .inr l
  | [] =>
    coverSize 64 closed.1
    let ws ← ways c rows closed.2
    return .inl (← finish n parts ws)

private def bounded (b : Budget) : Budget :=
  { b with bytes := min b.bytes 65536, units := min b.units 32768 }

private def selected (c : TemporalContext) : Except Stop JudgedT := do
  unless c.refined.steps.context.constraints.isEmpty && c.refined.steps.properties.isEmpty &&
      c.refined.standings.isEmpty do throw .unsupported
  let [j] := c.judged | throw .unsupported
  let [(k, .selected _)] := c.standings | throw .unsupported
  unless k = j.at_ do throw .unsupported
  return j

def temporal (b : Budget) (c : TemporalContext) (closed : Tree × List V) :
    Except Stop Candidate := do
  let j ← selected c
  (search c j closed).run' (bounded b)

-- Keep the original context at the call site. Its temporal projection
-- uses every expanded duty. The cover is mandatory for a proof or a
-- viewed refutation and is absent on a plain refutation.
private def withCover (c : BehaviorContext) (j : JudgedT) (closed : Tree × List V) :
    Job (Candidate × Option Tree) := do
  let viewed := !c.model.views.isEmpty
  if viewed then
    if let .leaf := closed.1 then throw .missingView
  let result ← search c.temporal j closed
  match result with
  | .inl _ => return (result, some closed.1)
  | .inr _ =>
    if !viewed then return (result, none)
    -- indexRows has checked the full expansion, even off the loop.
    coverSize 64 closed.1
    return (result, some closed.1)

def behavior (b : Budget) (c : BehaviorContext) (closed : Tree × List V) :
    Except Stop (Candidate × Option Tree) := do
  unless c.owes.isEmpty && c.model.expansion.vacant.isEmpty do throw .unsupported
  let j ← selected c.temporal
  (withCover c j closed).run' (bounded b)


/-! Metered positive products for an entire ordered family. The standalone
entries above retain their original wire limits. Here the caller owns
the single cover and has already paid for its states and raw rows. -/

private abbrev Marked := Table (List (V × List Nat))

-- Compute changes once per clause and state, including the stuttering
-- successor when marking. A gap or fault cannot become a disabled action.
private def markedRows (c : TemporalContext) (vs : List V) (raw : List (List V)) :
    Job (Marked × Map Way × Nat × Nat) := do
  let f := c.fairness
  let count := f.clauses.length
  spend vs.length
  if vs.length != raw.length then throw .cover
  let mut rows : Rows := ∅
  let mut marked : Marked := ∅
  for v in vs, ws in raw do
    let size := 1 + ws.length
    spend (size * (1 + count))
    -- One bare node, its row and the bare and marked arcs. The search
    -- indices refer to existing state values. Each mark has at most
    -- digits(2*count) octets. Debit before building either row.
    reserve (12 + size * (10 + 2 * count * ((2 * count).log2 / 7 + 1)))
      (size * (6 + 4 * count))
    let mut changes : Array (Bool × List V) := #[]
    for a in f.clauses do
      match f.changes a v with
      | .gap _ => throw .gap
      | .fault => throw .fault
      | .ok us =>
        spend (us.length * size)
        changes := changes.push (a.strong, us)
    let mut row := #[]
    for w in v :: ws do
      let mut marks : Array Nat := #[]
      let mut i := 0
      for (strong, us) in changes do
        if us.isEmpty then marks := marks.push i
        else if mem w us then marks := marks.push (if strong then i+1 else i)
        i := i + 2
      row := row.push (w, marks.toList)
    rows := rows.insert v (v :: ws)
    marked := marked.insert v row.toList
  let before ← get
  let ws ← ways c rows vs
  let after ← get
  return (marked, ws, before.bytes - after.bytes, before.units - after.units)

-- Extend through the cached rows, retaining raw duplicates. Pay for the
-- maximum width of identifiers and all possible marks before insertion.
private def grow (x : Product) (rows : Marked) (gs : List (List Bool)) :
    Nat → Nat → Net → Job Net
  | 0, _, _ => throw .incomplete
  | fuel + 1, i, n => do
    let some (v, bs) := n.nodes[i]? | return { n with edges := n.edges.reverse }
    let some row := rows.get? v | throw .cover
    let base := 2 * x.context.fairness.clauses.length
    let width := x.bodies.length
    let mut net := n
    for (w, marks) in row do
      spend (gs.length * (1 + width))
      for cs in gs do
        if carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs then
          let b ← get
          if b.arcs == 0 then throw (.exhausted "arcs")
          set { b with arcs := b.arcs - 1 }
          spend (width + base)
          let m := marks.length + width
          -- At most four base-128 digits per id under the 64 MiB cap.
          reserve (8 + (m + 1) * ((base + width).log2 / 7 + 1)) (2 + 2*m)
          let (next, dst) ← intern net w cs
          let labels := marks ++ bodyMarks (x.values · v) x.bodies bs base x.bodies
          net := { next with edges := ⟨i, dst, labels⟩ :: next.edges }
    grow x rows gs fuel (i + 1) net

-- Reuse the checked ordering convention of finish, but the flat arc
-- vector is bounded by remaining bytes and units instead of 4096 items.
-- Arc bodies were charged by grow, including both renamed endpoints.
private def assemble (n : Net) (parts : Parts) (ws : Map Way) : Job Proof := do
  let p ← finish { n with edges := [] } parts ws
  number n.edges.length
  spend (parts.order.length + 2 * n.edges.length)
  let mut ids : Std.HashMap Nat Nat := ∅
  for old in parts.order do ids := ids.insert old ids.size
  let mut outgoing : Std.HashMap Nat (List Arc) := ∅
  for a in n.edges.reverse do
    let some src := ids.get? a.src | throw .incomplete
    let some dst := ids.get? a.dst | throw .incomplete
    outgoing := outgoing.insert src (⟨src, dst, a.marks⟩ :: outgoing.getD src [])
  let mut arcs := #[]
  for (_, entries) in p.nodes.toList do
    for (_, i) in entries do
      for a in outgoing.getD i [] do arcs := arcs.push a
  if arcs.size != n.edges.length then throw .incomplete
  return { p with arcs := arcs.toList }

-- Kosaraju in sink-first order. Starting on the transpose ensures that
-- the second pass never crosses to an unvisited component. The worklist
-- holds one discovery per arc and one finish marker per visited node.
private abbrev Adj := Std.HashMap Nat (List Nat)

private def walk (adj : Adj) (bound root : Nat) (seen : SetN) (order : List Nat) :
    Job (SetN × List Nat) := do
  let mut stack := [(root, false)]
  let mut found := seen
  let mut out := order
  for _ in [:bound] do
    let (v, done) :: rest := stack | return (found, out)
    stack := rest
    if done then out := v :: out
    else if !found.contains v then
      found := found.insert v
      stack := (v, true) :: stack
      for w in adj.getD v [] do stack := (w, false) :: stack
  throw .incomplete

-- An interval of components is closed relative to all later intervals.
-- Split it in half, rather than peeling off one transient SCC per level.
private def combine (cs : List Cond) (groups : Array (List Nat × List Arc)) :
    Nat → Nat → Nat → Nat → Job Parts
  | 0, _, _, _ => throw (.exhausted "empty depth")
  | d + 1, offset, lo, hi => do
    if hi ≤ lo + 1 then
      let some (ns, arcs) := groups[lo]? | throw .incomplete
      return ← solve cs (d + 1) offset ns arcs
    piece
    let mid := (lo + hi) / 2
    let low ← combine cs groups d offset lo mid
    let cut := offset + low.order.length
    let high ← combine cs groups d cut mid hi
    spend (1 + low.order.length + low.fair.length)
    return ⟨low.order ++ high.order, .split cut low.dead high.dead, low.fair ++ high.fair⟩

private def components (x : Product) (n : Net) : Job Parts := do
  if n.nodes.isEmpty then return ← decompose x n
  let bound := 2 * n.nodes.size + n.edges.length + 2
  -- Both passes together examine each node and arc a constant number
  -- of times. Charge both adjacency indices and the stack up front.
  spend (12 * bound)
  reserve (12 * bound)
  let mut fwd : Adj := ∅
  let mut rev : Adj := ∅
  let mut outgoing : Std.HashMap Nat (List Arc) := ∅
  for a in n.edges do
    fwd := fwd.insert a.src (a.dst :: fwd.getD a.src [])
    rev := rev.insert a.dst (a.src :: rev.getD a.dst [])
    outgoing := outgoing.insert a.src (a :: outgoing.getD a.src [])
  let mut seen : SetN := ∅
  let mut order := []
  for v in [:n.nodes.size] do
    unless seen.contains v do
      let (next, post) ← walk rev bound v seen order
      seen := next
      order := post
  let mut used : SetN := ∅
  let mut groups := #[]
  for v in order do
    unless used.contains v do
      let (next, ns) ← walk fwd bound v used []
      used := next
      let members := ns.foldl (fun s i => s.insert i) (∅ : SetN)
      let mut internal := []
      for i in ns do
        for a in outgoing.getD i [] do
          if members.contains a.dst then internal := a :: internal
      groups := groups.push (ns, internal)
  combine x.conds groups 64 0 0 groups.size

private def positive (c : TemporalContext) (j : JudgedT) (vs : List V)
    (rows : Marked) (ws : Map Way) : Job (Option Proof) := do
  let x := c.product j
  let atoms := j.form.atoms
  spend (vs.length * (1 + atoms.length))
  for v in vs do
    for i in atoms do
      match j.truth i v with
      | .gap _ => throw .gap
      | .fault => throw .fault
      | .ok _ => pure ()
  let b ← get
  let width := x.bodies.length
  if b.vectors == 0 || width > b.vectors.log2 then throw (.exhausted "vectors")
  reserve ((1 + width) * 2^width)
  let gs ← guesses width
  let mut n : Net := {}
  for v in c.base.starts do
    spend (gs.length * (1 + width))
    for bs in gs do
      if viable (x.values · v) x.bodies bs && !j.form.plain.value (x.values · v) x.bodies bs then
        reserve 4
        let (next, _) ← intern n v bs
        n := next
  let net ← grow x rows gs (b.nodes + 1) 0 n
  let parts ← components x net
  if !parts.fair.isEmpty then return none
  return some (← assemble net parts ws)

-- Account for the source echoes as well as the products. Values are
-- borrowed from the reader. Charge their encoded payload even so.
private def echoes (c : BehaviorContext) : Job Unit := do
  let names : List String → Job Unit := fun (xs : List String) => do
    lengthOf xs.length
    for s in xs do
      spend
      number s.utf8ByteSize
      reserve s.utf8ByteSize (2 * s.utf8ByteSize)
  reserve 2
  if let some rules := c.refined.steps.setting then
    number rules.position
    names rules.names
  lengthOf c.model.expansion.instances.length
  for a in c.model.expansion.instances do
    spend
    number a.at_.position
    number a.at_.index
    reserve 1
    names a.names
    lengthOf a.values.length
    for v in a.values do valueSize 64 v
  lengthOf c.model.views.length
  for k in c.model.views do
    spend
    number k.position
    number k.index
  lengthOf c.judged.length

/-- Exactly one fair continuation map, debited again for each logical copy.
An accepting component only requests a separate violation route. The
position, list index and conjunct index identify the first stopped duty. -/
def metered (budget : Budget) (source : BehaviorContext) (vs : List V) (raw : List (List V)) :
    Except (Nat × Nat × Nat × Stop)
      (Sum (Nat × Nat × Nat) (List (Occurrence × Products) × Budget)) := do
  let c := source.temporal
  let first :: _ := c.judged | throw (0, 0, 0, .unsupported)
  let initial := { budget with bytes := min budget.bytes 67108864, units := min budget.units 67108864 }
  let ((rows, waysMap, bytes, units), rest) ← ((echoes source *> markedRows c vs raw).run initial).mapError
    (fun why => (first.at_.position, first.at_.index, 0, why))
  let mut left := rest
  let mut out := #[]
  let mut used := false
  for j in c.judged do
    let key := j.at_
    let here := fun (i : Nat) (why : Stop) => (key.position, key.index, i, why)
    let header : Job Unit := do
      spend
      reserve 5 2
      number key.position
      number key.index
    let (_, next) ← (header.run left).mapError (here 0)
    left := next
    let mut ps : Array Proof := #[]
    for f in j.form.conjuncts do
      let part := onePart c j f
      let task : Job (Option Proof) := do
        reserve 1 2
        if used then reserve bytes (units - bytes)
        positive part { j with form := f } vs rows waysMap
      let (some p, next) ← (task.run left).mapError (here ps.size)
        | return .inl (key.position, key.index, ps.size)
      left := next
      used := true
      ps := ps.push p
    out := out.push (key, Products.parts ps.toList)
  return .inr (out.toList, left)

end F0.V11.Compiled.ProductFeed

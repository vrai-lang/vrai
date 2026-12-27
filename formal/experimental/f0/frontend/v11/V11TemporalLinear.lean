import V11TemporalSearch

/-!
# Untrusted search for temporal proofs, linear in the product

It finds the same proofs as `V11TemporalSearch` for properties that hold, and nothing for the others. That search
filters the whole list of arcs once for each component, and the whole list of steps once for each distance to a loop.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search.Linear

/-- At each node its arcs: the target, and the marks as bits. -/
abbrev Out := Array (Array (Nat × Nat))

/-- The strongly connected components. No arc goes from one to a later one. -/
def sccs (out : Out) : Array (Array Nat) := Id.run do
  let n := out.size
  let mut index := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut on := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comps : Array (Array Nat) := #[]
  let mut time := 0
  for root in [0:n] do
    if index[root]! != 0 then continue
    time := time + 1
    index := index.set! root time
    low := low.set! root time
    stack := stack.push root
    on := on.set! root true
    let mut work : Array (Nat × Nat) := #[(root, 0)]
    while !work.isEmpty do
      let (v, k) := work.back!
      work := work.pop
      if k < out[v]!.size then
        work := work.push (v, k + 1)
        let w := (out[v]![k]!).1
        if index[w]! == 0 then
          time := time + 1
          index := index.set! w time
          low := low.set! w time
          stack := stack.push w
          on := on.set! w true
          work := work.push (w, 0)
        else if on[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          let mut comp : Array Nat := #[]
          let mut more := true
          while more do
            let w := stack.back!
            stack := stack.pop
            on := on.set! w false
            comp := comp.push w
            more := w != v
          comps := comps.push comp
  return comps

/-- Each component with the arcs inside it, by the places of its nodes there, and whether no arc leaves it. -/
def parts (out : Out) : Array (Array Nat × Out × Bool) := Id.run do
  let comps := sccs out
  let mut home := Array.replicate out.size 0
  let mut place := Array.replicate out.size 0
  for i in [0:comps.size] do
    let comp := comps[i]!
    for k in [0:comp.size] do
      home := home.set! comp[k]! i
      place := place.set! comp[k]! k
  let mut found := #[]
  for i in [0:comps.size] do
    let comp := comps[i]!
    let inner := comp.map fun v => (out[v]!.filter fun a => home[a.1]! == i).map fun a => (place[a.1]!, a.2)
    found := found.push (comp, inner, comp.all fun v => out[v]!.all fun a => home[a.1]! == i)
  return found

private def absent (inner : Out) (extra : Nat) : Cond → Bool :=
  let any := fun b => extra.testBit b || inner.any (·.any fun a => a.2.testBit b)
  let all := fun b => inner.all (·.all fun a => a.2.testBit b)
  fun | .often c => !any c | .strong i t => !(any t || all i)

/-- As `Search.solve`: the components that a fair run may stay in, and a proof if there are none. -/
partial def solve (cs : List Cond) (out : Out) : Array (Array Nat × Out) × Piece := Id.run do
  let mut fair := #[]
  let mut pieces : Array Piece := #[]
  for (comp, inner, _) in parts out do
    if inner.all (·.isEmpty) then
      pieces := pieces.push (comp.toList, fun _ => .done)
      continue
    match cs.find? (absent inner 0) with
    | none =>
      fair := fair.push (comp, inner)
      pieces := pieces.push (comp.toList, fun _ => .done)
    | some (.often c) => pieces := pieces.push (comp.toList, fun _ => .often c)
    | some (.strong i t) =>
      let (more, order, p) := solve cs (inner.map (·.filter (·.2.testBit i)))
      fair := fair ++ more.map fun (vs, o) => (vs.map (comp[·]!), o)
      pieces := pieces.push (order.map (comp[·]!), fun k => .strong i t (p k))
  return (fair, join pieces.toList)

def bits (width mask : Nat) : List Nat := (List.range width).filter mask.testBit
def maskOf (marks : List Nat) : Nat := marks.foldl (fun m b => m ||| 1 <<< b) 0

/-- The states in the order of a tree, and what each steps to: itself, and then as the kernel lists them. -/
structure Space where
  states : Array V
  number : Std.TreeMap V Nat V.cmp
  next : Out

-- Use full value equality on every hash collision, including large integers.
private partial def stateHash : V → UInt64
  | .bool b => hash b
  | .int z => hash z
  | .con k vs => vs.foldl (fun h v => mixHash h (stateHash v)) (hash k)
  | .list vs => vs.foldl (fun h v => mixHash h (stateHash v)) (hash vs.length)

def spaceOf (c : TemporalContext) (all : List V) (step : V → List V := legal.steps c.base) : Option Space := do
  -- Store an input position at each distinct key. The sorted walk
  -- gives its state number without inserting every state a second time.
  let index := all.zipIdx.foldl (fun m (v, i) => m.insert v i) (∅ : Std.TreeMap V Nat V.cmp)
  let mut ranks := Array.replicate all.length 0
  let mut sorted := Array.emptyWithCapacity index.size
  for (v, i) in index do
    ranks := ranks.set! i sorted.size
    sorted := sorted.push v
  let number := index.map fun _ i => ranks[i]!
  -- Resolve step and action targets by value. The ordered tree still
  -- determines every state number and the order of all certificate rows.
  let target :=
    letI : BEq V := ⟨V.same⟩
    letI : Hashable V := ⟨stateHash⟩
    let targets := number.foldl (fun m v i => m.insert v i)
      (Std.HashMap.emptyWithCapacity sorted.size : Std.HashMap V Nat)
    fun v => targets.get? v
  -- Weak clauses use the same bit for disabled and taken. Strong
  -- clauses use the following bit for taken. Compute both once per clause.
  let clauses := c.fairness.clauses.zipIdx.map fun (k, n) =>
    let idle : Nat := 1 <<< (2 * n)
    (k, idle, if k.strong then idle <<< 1 else idle)
  let next ← sorted.mapIdxM fun i v => do
    -- The first edge is the stutter at the rank just assigned to v.
    let ws := i :: (← (step v).mapM target)
    -- A failed action cannot satisfy answered. Reject it here, while computing its marks.
    let moves ← clauses.mapM fun (k, idle, taken) => do
      let .ok xs := c.fairness.changes k v | none
      -- Check whether the action is disabled before filtering out missing targets.
      pure (if xs.isEmpty then idle else 0, taken, xs.filterMap target)
    pure (ws.map fun w => (w, moves.foldl (init := 0) fun marks (idle, taken, xs) =>
      marks ||| (if xs.contains w then taken else idle))).toArray
  pure ⟨sorted, number, next⟩

/-- The same walk without a state that comes twice in a row. -/
def short : List Nat → List Nat
  | a :: b :: rest => if a == b then short (b :: rest) else a :: short (b :: rest)
  | xs => xs

/-- Extend the given fair loops backwards along concrete steps. Fail if a
    state has no path to any of the supplied loops. -/
def towards (states : Array V) (back : Array (Array Nat)) (seeds : Array (Option Way))
    (heads : Array Nat) : Option (Map Way) := do
  let mut ways := seeds
  let mut queue := heads
  let mut far := Array.replicate states.size 0
  let mut at_ := 0
  while at_ < queue.size do
    let w := queue[at_]!
    at_ := at_ + 1
    for v in back[w]! do
      if ways[v]!.isNone then
        far := far.set! v (far[w]! + 1)
        ways := ways.set! v (some (.step (far[w]! + 1) states[w]!))
        queue := queue.push v
  let found ← (states.toList.zip ways.toList).mapM fun (v, y) => y.map (v, ·)
  pure (treeOf found)

/-- A way for every state: a fair loop in each component that none leaves, and shortest paths to those. -/
def waysOf (c : TemporalContext) (s : Space) (wholeComponent : Bool := false) : Option (Map Way) := do
  let cs := fairConds 0 c.fairness.clauses
  let width := 2 * c.fairness.clauses.length
  let n := s.states.size
  let mut ways : Array (Option Way) := .replicate n none
  let mut queue : Array Nat := #[]
  for (comp, inner, bottom) in parts s.next do
    unless bottom do continue
    -- On a large closure only route through a bottom component that
    -- already meets every clause. No search for a smaller fair subgraph.
    let (vs, out) ← if wholeComponent then do
      guard (!cs.any (absent inner 0))
      pure (Array.range inner.size, inner)
    else (solve cs inner).1[0]?
    let arcs := (out.toList.zipIdx).flatMap fun (row, i) => row.toList.map fun (k, m) => (⟨i, k, bits width m⟩ : Arc)
    let walk := short ((← tour cs arcs 0).map fun i => comp[vs[i]!]!)
    let h :: rest := walk | none
    ways := ways.set! h (some (.loop ⟨[], s.states[h]!, rest.map (s.states[·]!)⟩))
    queue := queue.push h
  let mut back : Array (Array Nat) := .replicate n #[]
  for v in [0:n] do
    for (w, _) in s.next[v]! do back := back.modify w (·.push v)
  towards s.states back ways queue

/-- Try only concrete stutters with all clauses disabled. This needs no
    search for a fair tour of the large graph. -/
private def idleWays (c : TemporalContext) (s : Space) : Option (Map Way) := do
  let mut ways : Array (Option Way) := .replicate s.states.size none
  let mut roots := #[]
  let clauses := List.range c.fairness.clauses.length
  for i in [0:s.states.size] do
    let mask := s.next[i]![0]!.2
    if clauses.all (fun k => mask.testBit (2 * k)) then
      ways := ways.set! i (some (.loop ⟨[], s.states[i]!, []⟩))
      roots := roots.push i
  let n := s.states.size
  let mut back : Array (Array Nat) := .replicate n #[]
  for v in [0:n] do
    for (w, _) in s.next[v]! do back := back.modify w (·.push v)
  towards s.states back ways roots

/-- A proof for a property that holds, with its arcs in the order in which the kernel computes them. None if there is
    none here, whatever the reason: `Search.judge` says which. -/
def judge (c : TemporalContext) (s : Space) (ways : Map Way) (j : JudgedT)
    (f : Plain) (starts : List V) : Option Proof := do
  let x : Product := ⟨c, j.reads, f.bodies⟩
  let clauses := 2 * c.fairness.clauses.length
  let width := clauses + x.bodies.length
  let guesses := (vectors x.bodies.length).toArray
  let size := j.form.atoms.foldl max 0 + 1
  if s.states.any (!c.answered j ·) then none
  let truth := s.states.map fun v => (Array.range size).map fun i => j.form.atoms.contains i && j.reads i v
  let A := fun (v i : Nat) => (truth[v]!)[i]!
  let mut viables : Array (Array Nat) := #[]
  for v in [0:s.states.size] do
    viables := viables.push ((Array.range guesses.size).filter fun b => viable (A v) x.bodies guesses[b]!)
  let mut ids : Std.HashMap Nat Nat := ∅
  let mut nodes : Array (Nat × Nat) := #[]
  for v in starts do
    let some v := s.number.get? v | none
    for b in viables[v]! do
      if !f.value (A v) x.bodies guesses[b]! && !ids.contains (v * guesses.size + b) then
        ids := ids.insert (v * guesses.size + b) nodes.size
        nodes := nodes.push (v, b)
  let mut out : Out := #[]
  while out.size < nodes.size do
    let (v, b) := nodes[out.size]!
    let own := maskOf (bodyMarks (A v) x.bodies guesses[b]! clauses x.bodies)
    let mut row : Array (Nat × Nat) := #[]
    for (w, mask) in s.next[v]! do
      for d in viables[w]! do
        if carries (A v) x.bodies guesses[b]! guesses[d]! then
          let key := w * guesses.size + d
          let k ← match ids.get? key with
            | some k => pure k
            | none =>
              ids := ids.insert key nodes.size
              nodes := nodes.push (w, d)
              pure (nodes.size - 1)
          row := row.push (k, mask ||| own)
    out := out.push row
  let (fair, order, p) := solve x.conds out
  unless fair.isEmpty do none
  let mut new := Array.replicate nodes.size 0
  for (old, i) in order.zipIdx do new := new.set! old i
  let mut rows : Array (List (List Bool × Nat)) := .replicate s.states.size []
  let mut arcs : Array Arc := #[]
  for v in [0:s.states.size] do
    let here := (List.range guesses.size).filterMap fun b => (ids.get? (v * guesses.size + b)).map (b, ·)
    rows := rows.set! v (here.map fun (b, old) => (guesses[b]!, new[old]!))
    for (_, old) in here do
      for (k, mask) in out[old]! do arcs := arcs.push ⟨new[old]!, new[k]!, bits width mask⟩
  let tree := treeOf ((s.states.toList.zip rows.toList).filter (!·.2.isEmpty))
  pure ⟨ways, tree, arcs.toList, p 0⟩

/-- The bounded product search, with the caller's fallback if it finds no proof. -/
def inSpace (c : TemporalContext) (found : Option (Space × Map Way)) (fallback : JudgedT → FoundT) :
    JudgedT → FoundT :=
  fun j => match found.bind fun (s, ws) => judge c s ws j j.form.plain c.base.starts with
    | some p => .holds p
    | none => fallback j

/-- Acyclic apart from stutters. Each state's height is the longest path of changes
    remaining. A concrete step down (or a fair stutter at a sink) witnesses continuation.
    This pass labels the supplied closure without exploring a temporal product. -/
def layers (c : TemporalContext) (s : Space) : Option (Array Nat × Map Way) := do
  let mut height := Array.replicate s.states.size 0
  let mut ways := Array.replicate s.states.size (none : Option Way)
  for component in sccs s.next do
    let [i] := component.toList | none
    let v := s.states[i]!
    let mut h := 0
    let mut to := v
    for (k, _) in s.next[i]! do
      if k != i && height[k]! + 1 > h then
        h := height[k]! + 1
        to := s.states[k]!
    height := height.set! i h
    let way ← if h == 0 then do
      let loop : Loop V := ⟨[], v, []⟩
      guard (c.fairly loop)
      pure (Way.loop loop)
    else pure (Way.step h to)
    ways := ways.set! i (some way)
  let entries ← (s.states.toList.zip ways.toList).mapM fun (v, way) => way.map (v, ·)
  pure (height, treeOf entries)

/-- Together with spaceOf this checks answered on every concrete state.
A fault is not a false atom, even in a non-representative state. -/
private def truthRow (j : JudgedT) (atoms : List Nat) (v : V) : Option (List Bool) :=
  atoms.mapM fun a => do
    let .ok b := j.truth a v | none
    pure b

/-- Group states with a common label that agree on every atom. Include every marked
    transition from every member, even when two members have different successors.
    The overapproximation can lose proofs. It never supplies a counterexample. -/
private def groupRows (s : Space) (labels : Array Nat) (limit : Nat)
    (read : Nat → V → Option (List Bool)) : Option (Space × Array Nat) := do
  let mut classes : Std.HashMap (Nat × List Bool) Nat := ∅
  let mut reps : Array V := #[]
  let mut ids : Array Nat := #[]
  for i in [0:s.states.size] do
    let v := s.states[i]!
    let values ← read i v
    let key := (labels[i]!, values)
    let k := classes.getD key reps.size
    if k == reps.size then
      guard (k < limit)
      classes := classes.insert key k
      reps := reps.push v
    ids := ids.push k
  -- A concrete space already indexes each state by position. Reuse
  -- the tree when it covers precisely these states, keeping the
  -- original insertion order for repeated or differently indexed inputs.
  let number := if s.number.size == ids.size &&
      s.number.all (fun v i => s.states[i]?.any (v.same ·)) then
    s.number.map fun _ i => ids[i]!
  else
    s.states.zipIdx.foldl (fun m (v, i) => m.insert v ids[i]!) (∅ : Std.TreeMap V Nat V.cmp)
  let mut next : Out := .replicate reps.size #[]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := ∅
  for i in [0:s.states.size] do
    let a := ids[i]!
    for (k, marks) in s.next[i]! do
      let b := ids[k]!
      unless seen.contains (a, b, marks) do
        seen := seen.insert (a, b, marks)
        next := next.modify a (·.push (b, marks))
  pure (⟨reps, number, next⟩, ids)

def quotient (s : Space) (labels : Array Nat) (j : JudgedT) (limit : Nat) :
    Option (Space × Array Nat) :=
  groupRows s labels limit fun _ v => truthRow j j.form.atoms v

/-- Label the reply-free graph, from the bottom components up. Each
level picks one fairness clause in source order. A component can stay at
the highest level it reaches if the same mark is absent both inside it
and on the edges to that level. Otherwise try the next clauses in turn.
Level zero marks an unlabelled component, one with no missing condition.

For strong fairness a run may eventually be idle. Refine the levels
using only the idle edges within them. Each recursive call drops at
least one edge where a chosen strong action was enabled. -/
private partial def responseLevels (clauses : Array Cond) (out : Out) : Array Nat := Id.run do
  let mut levels := Array.replicate out.size 0
  let mut idle : Array (Option Nat) := .replicate out.size none
  let mut refineIdle := false
  for (comp, inner, _) in parts out do
    let mut below := 1
    let mut incoming := 0
    for v in comp do
      for (w, mask) in out[v]! do
        if levels[w]! > below then
          below := levels[w]!
          incoming := 0
        if levels[w]! == below then incoming := incoming ||| mask
    for shift in [0:clauses.size + 1] do
      let level := below + shift
      let some cond := clauses[(level - 1) % clauses.size]? | continue
      unless absent inner (if shift == 0 then incoming else 0) cond do continue
      for v in comp do
        levels := levels.set! v level
        if let .strong i _ := cond then
          idle := idle.set! v (some i)
          refineIdle := true
      break
  unless refineIdle do return levels
  let rest : Out := out.mapIdx fun v row => match idle[v]! with
    | none => #[]
    | some i => row.filter fun (w, m) => levels[w]! == levels[v]! && m.testBit i
  let sub := responseLevels clauses rest
  let width := levels.foldl max 0 + 1
  return levels.mapIdx fun v level => level + width * sub[v]!

/-- Parallel quotient edges may carry different marks. Their union
can only make a fair run easier to find. The certificate must pass
`Product.tight` on the original marks of each concrete step. -/
private def combineMarks (row : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut marks : Std.TreeMap Nat Nat := ∅
  for (w, m) in row do marks := marks.insert w (marks.getD w 0 ||| m)
  return marks.toList.toArray

/-- Lift a node assignment back to all concrete members of each class.
The arc list describes the quotient and cannot serve a one-piece checker. -/
private def expand (s q : Space) (ids : Array Nat) (proof : Proof) : Proof :=
  -- The quotient already assigned a class to each input position. If a
  -- state occurred twice, keep the map's last assignment as before.
  let distinct := q.number.size == ids.size
  let rows := s.states.toList.zipIdx.filterMap fun (v, i) => do
    let id ← if distinct then ids[i]? else q.number.get? v
    let representative ← q.states[id]?
    let row ← proof.nodes.find representative
    pure (v, row)
  { proof with nodes := treeOf rows }

/-- The goal of a one-state response or recurrence. Both response spellings
give the same outer always and body in Form.plain. Keep the original formula
and its predicate indices for the product and replay. -/
def responseGoal : Form Nat → Option (Form Nat)
  | .leadsTo p q | .always (.implies p (.eventually q)) =>
    if p.still && q.still then some q else none
  | .always (.eventually q) => if q.still then some q else none
  | _ => none

/-- For a response, stop the component walk at the reply. Restore all
steps for the quotient and check the body from every class. -/
def responseProduct (c : TemporalContext) (s : Space) (ways : Map Way) (j : JudgedT)
    (part : Form Nat) (limit : Nat) : Option (Nat × Proof) := do
  let goal ← responseGoal part
  let .always body := part.plain | none
  -- The reply uses atoms of this same part. Evaluate each occurrence
  -- once, retaining the checked rows in concrete state order for grouping.
  let atoms := part.atoms
  let rows ← s.states.mapM (truthRow j atoms)
  let waiting := s.states.mapIdx fun i v =>
    let row := atoms.zip rows[i]!
    let read := fun a => match row.lookup a with
      | some b => b
      | none => j.reads a v
    if goal.plain.value read [] [] then #[] else s.next[i]!
  let labels := responseLevels (fairConds 0 c.fairness.clauses).toArray waiting
  let one := { j with form := part }
  let (q, ids) ← groupRows s labels limit fun i _ => rows[i]?
  let p ← judge c { q with next := q.next.map combineMarks } ways one body q.states.toList
  pure (q.states.size, expand s q ids p)

def responseProof (c : TemporalContext) (s : Space) (ways : Map Way) (j : JudgedT)
    (part : Form Nat) (limit : Nat) : Option Proof :=
  (responseProduct c s ways j part limit).map Prod.snd

/-- Only the quotient enters the bounded search. Expand its node assignment for
    statewise replay, where the kernel recomputes the arcs at every concrete state.
    The arc list describes the quotient and cannot serve a one-piece checker. -/
def layeredProofs (c : TemporalContext) (states : List V) (limit : Nat)
    (byEnabled : Bool := false) : Option (JudgedT → Option Proof) := do
  let setup := do
    let s ← spaceOf c states
    let some (height, ways) := layers c s | do
      guard byEnabled
      -- Changes can cycle. The response atoms and the stutter marks
      -- distinguish phases even when there is no decreasing height.
      let labels := s.next.map fun row => row[0]!.2
      return (s, labels, ← idleWays c s)
    -- For a family, different instances may be the only fair action enabled
    -- in different states at one height. Combining their stutters can
    -- manufacture a fair loop. The first edge from spaceOf is the stutter.
    let labels := if byEnabled then
      height.mapIdx fun i h => (h <<< (2 * c.fairness.clauses.length)) ||| s.next[i]![0]!.2
      else height
    pure (s, labels, ways)
  let (s, labels, ways) ← setup
  return fun j => do
    let (q, ids) ← quotient s labels j limit
    let .holds proof := inSpace c (some (q, ways)) (fun _ => .failed "no quotient proof") j | none
    pure (expand s q ids proof)

/-- What `Search.judge` says of each property, from this search where it has a proof. Only for the others does the older
    one run, which also tells why there is none. -/
def verdicts (c : TemporalContext) (states : List V) : JudgedT → FoundT :=
  let found := do
    let s ← spaceOf c states
    pure (s, ← waysOf c s)
  let ways := Thunk.mk fun _ => Search.waysOf c states
  inSpace c found fun j => Search.judge c states ways.get j

end F0.V11.Search.Linear

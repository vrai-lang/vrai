import NativeSearch
import CheckBytes

/-! Filtered continuation and product proposals in V11TemporalLinear order.
The caller has checked FilteredHolds.shape and fits before product expansion. -/
namespace F0.V11.NativeSearch.Linear
open F0.V11.Compiled

/-- At each node its arcs: the target, and the marks as bits. -/
abbrev Out := Array (Array (Nat × Nat))

/-- The strongly connected components. No arc goes from one to a later one. -/
def sccs (out : Out) : Option (Array (Array Nat)) := do
  let n := out.size
  let mut index := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut on := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comps : Array (Array Nat) := #[]
  let mut time := 0
  -- A frame consumes one outgoing edge or finishes one vertex.
  let rounds := n + out.foldl (fun k row => k + row.size) 0
  for root in [0:n] do
    if index[root]! != 0 then continue
    time := time + 1
    index := index.set! root time
    low := low.set! root time
    stack := stack.push root
    on := on.set! root true
    let mut work : Array (Nat × Nat) := #[(root, 0)]
    for _ in [:rounds] do
      if work.isEmpty then break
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
          for _ in [:stack.size] do
            unless more do break
            let w := stack.back!
            stack := stack.pop
            on := on.set! w false
            comp := comp.push w
            more := w != v
          if more then none
          comps := comps.push comp
    unless work.isEmpty do none
  return comps

/-- Each component with the arcs inside it, by the places of its nodes there, and whether no arc leaves it. -/
def parts (out : Out) : Option (Array (Array Nat × Out × Bool)) := do
  let comps ← sccs out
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


-- Filtering by an unmet strong condition makes it permanently met.
private def solve (cs : List Cond) : Nat → Out → Option (Array (Array Nat × Out) × Piece)
  | 0, _ => none
  | fuel + 1, out => do
    let mut fair := #[]
    let mut pieces : Array Piece := #[]
    for (comp, inner, _) in ← parts out do
      if inner.all (·.isEmpty) then
        pieces := pieces.push (comp.toList, fun _ => .done)
        continue
      match cs.find? (absent inner 0) with
      | none =>
        fair := fair.push (comp, inner)
        pieces := pieces.push (comp.toList, fun _ => .done)
      | some (.often c) => pieces := pieces.push (comp.toList, fun _ => .often c)
      | some (.strong i t) =>
        let (more, order, p) ← solve cs fuel (inner.map (·.filter (·.2.testBit i)))
        fair := fair ++ more.map fun (vs, o) => (vs.map (comp[·]!), o)
        pieces := pieces.push (order.map (comp[·]!), fun k => .strong i t (p k))
    return (fair, ← join pieces.toList)

def bits (width mask : Nat) : List Nat := (List.range width).filter mask.testBit
def maskOf (marks : List Nat) : Nat := marks.foldl (fun m b => m ||| 1 <<< b) 0

/-- The states in the order of a tree, and what each steps to: itself, and then as the kernel lists them. -/
structure Space where
  states : Array V
  number : Std.TreeMap V Nat V.cmp
  next : Out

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
  -- V.same tests equality by V.cmp. Use that same ordered index for
  -- lookups, avoiding a second, recursive value hash.
  let target := fun v => number.get? v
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
  for _ in [:states.size] do
    if at_ ≥ queue.size then break
    let w := queue[at_]!
    at_ := at_ + 1
    for v in back[w]! do
      if ways[v]!.isNone then
        far := far.set! v (far[w]! + 1)
        ways := ways.set! v (some (.step (far[w]! + 1) states[w]!))
        queue := queue.push v
  guard (at_ == queue.size)
  let found ← (states.toList.zip ways.toList).mapM fun (v, y) => y.map (v, ·)
  treeOf found

/-- A way for every state: a fair loop in each component that none leaves, and shortest paths to those. -/
def waysOf (c : TemporalContext) (s : Space) : Option (Map Way) := do
  let cs := fairConds 0 c.fairness.clauses
  let width := 2 * c.fairness.clauses.length
  let n := s.states.size
  let mut ways : Array (Option Way) := .replicate n none
  let mut queue : Array Nat := #[]
  for (comp, inner, bottom) in ← parts s.next do
    unless bottom do continue
    let (fair, _) ← solve cs (cs.length + 1) inner
    let (vs, out) ← fair[0]?
    let arcs := (out.toList.zipIdx).flatMap fun (row, i) => row.toList.map fun (k, m) => (⟨i, k, bits width m⟩ : Arc)
    let walk := short ((← tour cs arcs 0).map fun i => comp[vs[i]!]!)
    let h :: rest := walk | none
    ways := ways.set! h (some (.loop ⟨[], s.states[h]!, rest.map (s.states[·]!)⟩))
    queue := queue.push h
  let mut back : Array (Array Nat) := .replicate n #[]
  for v in [0:n] do
    for (w, _) in s.next[v]! do back := back.modify w (·.push v)
  towards s.states back ways queue

-- Only a completed search with no positive proposal may ask the loop
-- producer. In particular, reaching a bound must never take that path.
def judge (c : TemporalContext) (s : Space) (ways : Map Way) (j : JudgedT)
    (f : Plain) (starts : List V) : Except Reason (Option Proof) := do
  let x : Product := ⟨c, j.reads, f.bodies⟩
  let clauses := 2 * c.fairness.clauses.length
  let width := clauses + x.bodies.length
  let guesses := (vectors x.bodies.length).toArray
  let size := j.form.atoms.foldl max 0 + 1
  if s.states.any (!c.answered j ·) then return none
  let truth := s.states.map fun v => (Array.range size).map fun i => j.form.atoms.contains i && j.reads i v
  let A := fun (v i : Nat) => (truth[v]!)[i]!
  let mut viables : Array (Array Nat) := #[]
  for v in [0:s.states.size] do
    viables := viables.push ((Array.range guesses.size).filter fun b => viable (A v) x.bodies guesses[b]!)
  let mut ids : Std.HashMap Nat Nat := ∅
  let mut nodes : Array (Nat × Nat) := #[]
  for v in starts do
    let some v := s.number.get? v | throw (.invalid "product start")
    for b in viables[v]! do
      if !f.value (A v) x.bodies guesses[b]! && !ids.contains (v * guesses.size + b) then
        ids := ids.insert (v * guesses.size + b) nodes.size
        nodes := nodes.push (v, b)
  let mut out : Out := #[]
  -- Each (state, guess) enters ids at most once.
  for _ in [:s.states.size * guesses.size] do
    if out.size == nodes.size then break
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
  unless out.size == nodes.size do throw (.exhausted "product nodes")
  let some (fair, order, p) := solve x.conds (x.conds.length + 1) out
    | throw (.exhausted "product components")
  unless fair.isEmpty do return none
  let mut new := Array.replicate nodes.size 0
  for (old, i) in order.zipIdx do new := new.set! old i
  let mut rows : Array (List (List Bool × Nat)) := .replicate s.states.size []
  let mut arcs : Array Arc := #[]
  for v in [0:s.states.size] do
    let here := (List.range guesses.size).filterMap fun b => (ids.get? (v * guesses.size + b)).map (b, ·)
    rows := rows.set! v (here.map fun (b, old) => (guesses[b]!, new[old]!))
    for (_, old) in here do
      for (k, mask) in out[old]! do arcs := arcs.push ⟨new[old]!, new[k]!, bits width mask⟩
  let some tree := treeOf ((s.states.toList.zip rows.toList).filter (!·.2.isEmpty))
    | throw (.exhausted "product tree")
  return some ⟨ways, tree, arcs.toList, p 0⟩

end F0.V11.NativeSearch.Linear

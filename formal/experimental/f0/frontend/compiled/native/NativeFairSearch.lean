import NativeSearch
import V11FairRefineCert

/-! Bounded proposals for v9. A fair component precludes a positive
certificate, but only a concrete source-fair lasso can refute a clause.
Neither proposal has authority to publish. -/
namespace F0.V11.NativeSearch
open SourceSem (Res)

private abbrev Visit := Std.HashSet Nat × List Nat

private def visit (next : Next) : Nat → Visit → Nat → Option Visit
  | 0, _, _ => none
  | fuel + 1, st, v => do
    if st.1.contains v then return st
    let (seen, out) ← (next.getD v []).foldlM (visit next fuel) (st.1.insert v, st.2)
    return (seen, v :: out)

private def components (nodes : List Nat) (arcs : List Arc) : Option (List (List Nat)) := do
  let fuel := nodes.length + 2
  let (_, order) ← nodes.foldlM (visit (nextOf arcs (·.src) (·.dst)) fuel) (∅, [])
  let back := nextOf arcs (·.dst) (·.src)
  let mut seen : Std.HashSet Nat := ∅
  let mut out : List (List Nat) := []
  for v in order do
    unless seen.contains v do
      let (more, comp) ← visit back fuel (seen, []) v
      seen := more
      out := comp :: out
  return out

-- A recursive descent fixes one additional strong condition on every
-- retained edge. It cannot become unmet again on a subset.
private def solve (cs : List Cond) : Nat → List Nat → List Arc → Option (List (List Arc) × Piece)
  | 0, _, _ => none
  | depth + 1, nodes, edges => do
    let mut fair : List (List Arc) := []
    let mut pieces : List Piece := []
    for comp in ← components nodes edges do
      let inside := Std.HashSet.ofList comp
      let arcs := edges.filter fun a => inside.contains a.src && inside.contains a.dst
      let met : Cond → Bool
        | .often c => arcs.any (·.has c)
        | .strong i t => arcs.any (·.has t) || arcs.all (·.has i)
      if arcs.isEmpty then
        pieces := (comp, fun _ => .done) :: pieces
        continue
      match cs.find? (!met ·) with
      | none =>
        fair := arcs :: fair
        pieces := (comp, fun _ => .done) :: pieces
      | some (.often c) => pieces := (comp, fun _ => .often c) :: pieces
      | some (.strong i t) =>
        let (more, order, p) ← solve cs depth comp (arcs.filter (·.has i))
        fair := more.reverse ++ fair
        pieces := (order, fun k => .strong i t (p k)) :: pieces
    return (fair.reverse, ← join pieces.reverse)

/-- The nodes in the order of their first numbers, and the arcs between them. -/
structure Net where
  nodes : Array (V × List Bool)
  arcs : List Arc
  deriving Inhabited

-- The closed set is already bounded by BoundedReach. A state has at
-- most 2^b distinct valuations, with b bounded by FairMap.shape.
private def unfoldAll (x : Product) (states : Nat) (starts : List (V × List Bool)) : Option Net := do
  let variants := vectors x.bodies.length
  let mut st := starts.foldl add (#[], ∅)
  let mut arcs : List Arc := []
  for i in [:states * variants.length] do
    let some (v, bs) := st.1[i]? | break
    for w in (v :: legal.steps x.context.base v) do
      for cs in variants do
        if carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs then
          st := add st (w, cs)
          let (_, k) ← (st.2.getD w []).find? (·.1 == cs)
          arcs := Arc.mk i k (x.marks v bs w) :: arcs
  guard (st.1.size ≤ states * variants.length)
  return ⟨st.1, arcs.reverse⟩
where
  add (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (n : V × List Bool) :=
    let rows := st.2.getD n.1 []
    if rows.any (·.1 == n.2) then st else (st.1.push n, st.2.insert n.1 ((n.2, st.1.size) :: rows))

/-- The nodes with their numbers, and the arcs as the kernel computes them. -/
def Net.finish (x : Product) (n : Net) (order : List Nat) : Option (Nodes × List Arc) := do
  let rows := (order.zipIdx).foldl (fun m (old, new) =>
    match n.nodes[old]? with
    | some (v, bs) => m.insert v ((bs, new) :: m.getD v [])
    | none => m) (∅ : Std.TreeMap V (List (List Bool × Nat)) V.cmp)
  let nodes ← treeOf rows.toList
  pure (nodes, ← x.arcs nodes)

def netStates (n : Net) (is : List Nat) : List V := is.filterMap fun i => (n.nodes[i]?).map (·.1)

private def early (l : Loop V) : Loop V := Id.run do
  let mut cur := l
  for _ in [:l.stem.length] do
    match cur.stem.reverse, cur.cycle.reverse with
    | v :: stem, w :: rest =>
      if !v.same w then break
      cur := ⟨stem.reverse, w, rest.reverse⟩
    | _, _ => break
  return cur

private def shorten (good : Loop V → Bool) (loop : Loop V) : Option (Loop V) := do
  let mut cur := loop
  for _ in [:loop.states.length + 1] do
    let l := early cur
    let stems := (List.range l.stem.length).map fun i => { l with stem := l.stem.eraseIdx i }
    let loops := (List.range l.cycle.length).filterMap fun i => match l.cycle.eraseIdx i with
      | [] => none
      | h :: t => some { l with head := h, tail := t }
    let some smaller := (stems ++ loops).find? good | return l
    cur := smaller
  none

def lassoIn (cs : List Cond) (n : Net) (starts : List Nat) (arcs : List Arc) : Option (Loop V) := do
  let inside := Std.HashSet.ofList (arcs.map (·.src))
  let path ← route n.arcs starts inside.contains
  let h ← path.getLast?
  match netStates n (← tour cs arcs h) with
  | [] => none
  | v :: vs => pure ⟨netStates n path.dropLast, v, vs⟩

def waysOf (c : TemporalContext) (states : List V) : Option (Map Way) := do
  let x := c.bare
  let n ← unfoldAll x states.length (states.map (·, []))
  let (fair, _) ← solve x.conds (x.conds.length + 1) (List.range n.nodes.size) n.arcs
  let loops ← fair.mapM fun arcs => do
    let l ← lassoIn x.conds { n with arcs } (arcs.map (·.src)) arcs
    shorten c.fairly l
  let steps := states.flatMap fun v => (legal.steps c.base v).map (v, ·)
  let rec grow (fuel n : Nat) (m : Std.TreeMap V Way V.cmp) :=
    match fuel with
    | 0 => m
    | fuel + 1 =>
      let more := steps.filter fun (v, w) => m.contains w && !m.contains v
      if more.isEmpty then m else grow fuel (n + 1) (more.foldl (fun m (v, w) => m.insert v (.step n w)) m)
  let ways := grow (states.length + 1) 1 (loops.foldl (fun m l => m.insert l.head (.loop l)) ∅)
  guard (states.all (ways.contains ·))
  treeOf ways.toList

def judge (c : TemporalContext) (states : List V) (ways : Map Way) (j : JudgedT) : Option Proof := do
  guard (states.all (c.answered j ·))
  let x := c.product j
  let f := j.form.plain
  let starts := c.base.starts.flatMap fun v => ((vectors x.bodies.length).filter fun bs =>
    viable (x.values · v) x.bodies bs && !f.value (x.values · v) x.bodies bs).map (v, ·)
  let n ← unfoldAll x states.length starts
  let (fair, order, p) ← solve x.conds (x.conds.length + 1) (List.range n.nodes.size) n.arcs
  guard fair.isEmpty
  let (nodes, arcs) ← n.finish x order
  return ⟨ways, nodes, arcs, p 0⟩

def okOr {α} (d : α) : Res α → α
  | .ok a => a
  | _ => d

inductive FairProposal where
  | holds (proof : FairProof)
  | refuted (clause : Nat) (path : Loop V)

-- Tour only the edges retained by solve, including its strong-condition
-- restrictions. Keep the first shortest witness for this exact clause.
private def refutingLoop (good : Loop V → Bool) (conds : List Cond) (net : Net)
    (starts : List Nat) (fair : List (List Arc)) : Option (Loop V) := do
  let mut best : Option (Loop V) := none
  for arcs in fair do
    let some path := lassoIn conds net starts arcs | continue
    unless good path do continue
    let short ← shorten good path
    match best with
    | some old => if short.states.length < old.states.length then best := some short
    | none => best := some short
  best

def judgeF (c : FairContext) (states : List V) (f : FairRefined) : Option FairProposal := do
  let goals := f.goals.fairness
  let model := c.model.fairness
  let answers := fun v => model.answered v && f.refined.sees v && goals.answered (f.refined.seen v)
  if let some _ := states.find? (!answers ·) then
    none
  let nodes := (states.map fun v => (v, ([] : List Bool))).toArray
  let place : Std.TreeMap V Nat V.cmp := states.zipIdx.foldl (fun m (v, i) => m.insert v i) ∅
  let data := states.map fun v => (v, f.refined.seen v, legal.steps c.program v,
    model.clauses.map fun k => okOr [] (model.changes k v))
  let images : Std.TreeMap V (List (List V)) V.cmp := data.foldl (fun m (_, a, _) =>
    if m.contains a then m else m.insert a (goals.clauses.map fun k => okOr [] (goals.changes k a))) ∅
  let mut numbers : List (Std.HashMap Nat Nat) := []
  let mut pieces : List Empty := []
  for (k, j) in goals.clauses.zipIdx do
    let conds := condsOf c k.strong
    let stays := data.flatMap fun (v, a, next, taken) =>
      let ws := ((images.getD a [])[j]?).getD []
      (v :: next).filterMap fun w => do
        if mem (f.refined.seen w) ws || (!k.strong && ws.isEmpty) then none
        pure (Arc.mk (← place.get? v) (← place.get? w)
          (marksOf w 0 model.clauses taken ++ if ws.isEmpty then [] else [enabledMark c]))
    let (fair, order, p) ← solve conds (conds.length + 1) (List.range nodes.size) stays
    if !fair.isEmpty then
      -- The stem may take the target action. Route from real starts on
      -- the entire closed graph, without dropping missing endpoints.
      let starts ← c.program.starts.mapM (place.get? ·)
      let rows ← data.mapM fun (v, _, next, _) => do
        let i ← place.get? v
        (v :: next).mapM fun w => do
          return Arc.mk i (← place.get? w) []
      let path ← refutingLoop (c.refutes f k) conds ⟨nodes, rows.flatten⟩ starts fair
      return .refuted j path
    numbers := numbers ++ [Std.HashMap.ofList order.zipIdx]
    pieces := pieces ++ [p 0]
  -- Only a universal proof needs a continuation from every state.
  let ways ← waysOf c.temporal states
  let stations ← treeOf ((data.zipIdx.map fun ((v, a, next, taken), i) =>
    (v, Station.mk (numbers.map (·.getD i 0)) a next taken)).mergeSort fun a b => (V.cmp a.1 b.1).isLE)
  let p : FairProof := ⟨ways, stations, ← treeOf images.toList, []⟩
  let mut graphs := []
  for ((k, j), e) in goals.clauses.zipIdx.zip pieces do
    let some arcs := p.arcs c j k.strong | none
    graphs := graphs ++ [(arcs, e)]
  return .holds { p with graphs }

end F0.V11.NativeSearch

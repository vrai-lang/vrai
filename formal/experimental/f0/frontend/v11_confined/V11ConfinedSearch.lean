import V11TemporalLinear
import V11ConfinedQuote

/-!
# Untrusted search for properties within constraints

Finds the states within the constraints with `V11RefineSearch`. For each judged property it then looks for a trace on which a
part about states or steps fails, in the order of the search, for a fair lasso within the constraints, and for a proof. The
components are those of `V11TemporalSearch`, on the graph of the admitted steps.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open Lean (Json)

partial def unfoldBy (step : V → List V) (x : Product) (starts : List (V × List Bool)) : Net :=
  go (starts.foldl add (#[], ∅)) 0 []
where
  add (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (n : V × List Bool) :=
    let rows := st.2.getD n.1 []
    if rows.any (·.1 == n.2) then st else (st.1.push n, st.2.insert n.1 ((n.2, st.1.size) :: rows))
  go (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (i : Nat) (arcs : List Arc) : Net :=
    match st.1[i]? with
    | none => ⟨st.1, arcs.reverse⟩
    | some (v, bs) =>
      let next := (v :: step v).flatMap fun w =>
        ((vectors x.bodies.length).filter fun cs =>
          carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs).map (w, ·)
      let st := next.foldl add st
      let arcs := next.foldl (fun arcs (w, cs) =>
        match (st.2.getD w []).find? (·.1 == cs) with
        | some (_, k) => ⟨i, k, x.marks v bs w⟩ :: arcs
        | none => arcs) arcs
      go st (i + 1) arcs

def Net.finishBy (step : V → List V) (x : Product) (n : Net) (order : List Nat) (empty : Empty) : Option Dead := do
  let rows := (order.zipIdx).foldl (fun m (old, new) =>
    match n.nodes[old]? with
    | some (v, bs) => m.insert v ((bs, new) :: m.getD v [])
    | none => m) (∅ : Std.TreeMap V (List (List Bool × Nat)) V.cmp)
  let nodes := treeOf rows.toList
  pure ⟨nodes, ← x.arcsBy step nodes, empty, false⟩

/-! ## The states within the constraints -/

/-- Each state in the order of the search, with a trace to it, last state first. -/
structure Trails where
  order : List V
  from_ : Std.TreeMap V (Option V) V.cmp

instance : Inhabited Trails := ⟨[], ∅⟩

partial def Trails.to (t : Trails) (v : V) : List V :=
  match (t.from_.get? v).join with
  | some w => v :: t.to w
  | none => [v]

partial def trails (c : Context) : Trails :=
  let add := fun (st : Trails × List V) (from_ : Option V) (v : V) =>
    if st.1.from_.contains v then st else (⟨v :: st.1.order, st.1.from_.insert v from_⟩, v :: st.2)
  let rec go (st : Trails × List V) : List V → Trails
    | [] => if st.2.isEmpty then st.1 else go (st.1, []) st.2.reverse
    | v :: rest => go ((onward c v).foldl (add · (some v)) st) rest
  let t := go ((c.base.starts.filter (admitted c none)).foldl (add · none) (⟨[], ∅⟩, [])) []
  { t with order := t.order.reverse }

/-- Every trace to a place that the engine judges: each start, and each raw step from a state within the constraints. -/
def visited (c : Context) (t : Trails) : List (List V) :=
  c.base.starts.map ([·]) ++ t.order.flatMap fun v => (legal.steps c.base v).map (· :: t.to v)

/-! ## Answers -/

inductive FoundQ where
  | holds (p : KeptQ)
  | broken (tr : List V)
  | refuted (l : Loop V)
  /-- Something has no answer, so that neither passes. -/
  | undefined
  /-- No part fails, but no fair behavior goes on from a state. -/
  | unclosed

/-- A way for every state, or a state without one and why. -/
def waysQ (c : ConfinedContext) (states : List V) : Except (V × Option Dead) (Map Way) :=
  let x : Product := ⟨c.strict, fun _ _ => false, []⟩
  let step := onward c.context
  let n := unfoldBy step x (states.map (·, []))
  let (fair, _) := solve x.conds (List.range n.nodes.size) n.arcs
  let loops := fair.filterMap fun arcs => do
    let l ← lassoIn x.conds { n with arcs } (arcs.map (·.src)) arcs
    pure (shorten c.fairly l)
  let steps := states.flatMap fun v => (step v).map (v, ·)
  let rec grow (fuel n : Nat) (m : Std.TreeMap V Way V.cmp) :=
    match fuel with
    | 0 => m
    | fuel + 1 =>
      let more := steps.filter fun (v, w) => m.contains w && !m.contains v
      if more.isEmpty then m else grow fuel (n + 1) (more.foldl (fun m (v, w) => m.insert v (.step n w)) m)
  let ways := grow (states.length + 1) 1 (loops.foldl (fun m l => m.insert l.head (.loop l)) ∅)
  match states.find? (!ways.contains ·) with
  | none => .ok (treeOf ways.toList)
  | some v =>
    let n := unfoldBy step x [(v, [])]
    let (_, order, p) := solve x.conds (List.range n.nodes.size) n.arcs
    .error (v, n.finishBy step x order (p 0))

private abbrev ContinuationEdges := Std.TreeMap V (List V) V.cmp

/-- A prefix of a breadth-first walk. Count stutters against the arc budget.
Omitting an edge can lose a witness but cannot certify a spurious one:
marks still use raw enabling, and the kernel checks every loop again. -/
private def sampleQ (nodes arcs : Nat) (edges : ContinuationEdges) (starts : List V) : ContinuationEdges := Id.run do
  let mut graph : ContinuationEdges := ∅
  let mut todo := starts.toArray
  let mut i := 0
  let mut left := arcs
  while h : i < todo.size do
    if graph.size ≥ nodes || left == 0 then break
    let v := todo[i]
    i := i + 1
    if graph.contains v then continue
    let ws := (edges.getD v []).take (left - 1)
    left := left - 1 - ws.length
    graph := graph.insert v ws
    todo := todo ++ ws.toArray
  return graph

private def loopsInQ (nodes arcs : Nat) (c : ConfinedContext) (edges : ContinuationEdges) : List (Loop V) :=
  let g := sampleQ nodes arcs edges (c.base.starts.filter (admitted c.context none))
  let x : Product := ⟨c.strict, fun _ _ => false, []⟩
  let n := unfoldBy (fun v => (g.getD v []).filter g.contains) x (g.keys.map (·, []))
  let (fair, _) := solve x.conds (List.range n.nodes.size) n.arcs
  fair.filterMap fun arcs => do
    let l ← lassoIn x.conds { n with arcs } (arcs.map (·.src)) arcs
    pure (shorten c.fairly l)

/-- Witness fair continuation over the admitted part of a closed safety table. -/
def routesQ (nodes arcs : Nat) (c : ConfinedContext) (states : List V) : Option (Map Way) := do
  let edges : ContinuationEdges := states.foldl (fun acc v => acc.insert v (onward c.context v)) ∅
  let back := edges.toList.foldl (fun (acc : ContinuationEdges) (v, ws) =>
    ws.foldl (fun a w => a.insert w (v :: a.getD w [])) acc) ∅
  let mut ways : Std.TreeMap V Way V.cmp := ∅
  let mut todo := #[]
  -- Check stationary continuations locally, even in components outside
  -- the sample. Only raw disabledness justifies staying at a state.
  for v in states do
    if c.fairness.clauses.all (fun k => c.fairness.idle k v) then
      ways := ways.insert v (.loop ⟨[], v, []⟩)
      todo := todo.push (v, 0)
  let mut i := 0
  for sampleLoops in [false, true] do
    if sampleLoops then
      if ways.size == states.length then break
      for l in loopsInQ nodes arcs c edges do
        unless ways.contains l.head do
          ways := ways.insert l.head (.loop l)
          todo := todo.push (l.head, 0)
    while h : i < todo.size do
      let (w, n) := todo[i]
      i := i + 1
      for v in back.getD w [] do
        unless ways.contains v do
          ways := ways.insert v (.step (n + 1) w)
          todo := todo.push (v, n + 1)
  guard (states.all ways.contains)
  pure (treeOf ways.toList)

/-- Longest distances to leaves of the changing graph. The last
successor removed gives a continuation as well as a height.
A changing cycle leaves some count positive. -/
def descendingWaysQ (c : ConfinedContext) (vs : List V) : Option (List (V × Way)) := do
  let mut back : Std.TreeMap V (List V) V.cmp := ∅
  let mut count : Std.TreeMap V Nat V.cmp := ∅
  let mut work : Array (V × Way) := #[]
  for v in vs do
    let ws := (onward c.context v).filter (!v.same ·)
    count := count.insert v ws.length
    for w in ws do back := back.insert w (v :: back.getD w [])
    if ws.isEmpty then work := work.push (v, .loop ⟨[], v, []⟩)
  let mut i := 0
  let mut rank : Std.TreeMap V Way V.cmp := ∅
  while h : i < work.size do
    let (v, way) := work[i]
    i := i + 1
    rank := rank.insert v way
    for w in back.getD v [] do
      let m := count.getD w 0
      if m == 1 then work := work.push (w, .step (way.left + 1) v)
      count := count.insert w (m-1)
  guard (rank.size == vs.length)
  return rank.toList

/-- Reuse the continuation checks, including raw fairness at leaves.
Check idle states even when admitted changes are also available. -/
def stabilityQ (c : ConfinedContext) (states : List V) (j : JudgedQ) (ways : Map Way) : Bool :=
  states.all fun v =>
    let next := onward c.context v
    (ways.find v).any (leadsQWith c ways v next) && c.fairness.answered v &&
      StabilityQ.row c j ways v next

private structure PendingQ where
  ids : Std.TreeMap V Nat V.cmp := ∅
  todo : Array V := #[]
  arcs : Array Arc := #[]

private def PendingQ.add (g : PendingQ) (v : V) : PendingQ :=
  if g.ids.contains v then g else
    { g with ids := g.ids.insert v g.todo.size, todo := g.todo.push v }

/-- A bad response guesses that the goal stays false. A bad persistence
suffix guesses that the goal does not stay true. That second guess must
propagate unchanged as long as the goal holds. If it ever fails we decline
the proof, leaving counterexamples to replay from an admitted start. -/
private def pendingQ (c : ConfinedContext) (states : List V) (j : JudgedQ) (p : Form Nat)
    (nodes arcs : Nat) : Except String (Nat × Dead) := do
  let (trigger, goal, reply) ← match p with
    | .leadsTo a b | .always (.implies a (.eventually b)) => do
      unless a.still && b.still do throw "expected a response between state predicates"
      pure (a.plain, b.plain, true)
    | .always (.implies (.atom a) (.always (.atom b))) => pure (Plain.atom a, Plain.atom b, false)
    | _ => throw "expected a response or atomic persistence"
  let .always f := p.plain | throw "expected an always suffix"
  let x := c.product (j.about p) f
  -- Neither side needs a temporal guess. The only guess belongs to the suffix.
  let holds := fun (q : Plain) v => q.value (x.values · v) [] []
  let mut g : PendingQ := {}
  for v in states do
    unless j.answered p v do throw "undefined suffix predicate"
    if holds trigger v && (!reply || !holds goal v) then
      if g.todo.size ≥ nodes then throw "pending state budget"
      g := g.add v
  let mut i := 0
  while h : i < g.todo.size do
    let v := g.todo[i]
    for w in v :: onward c.context v do
      -- The stutter also checks the goal at the trigger itself.
      if reply then
        if holds goal w then continue
      else unless holds goal w do throw "persistence goal lost"
      if g.arcs.size ≥ arcs then throw "pending arc budget"
      if !g.ids.contains w && g.todo.size ≥ nodes then throw "pending state budget"
      g := g.add w
      let some k := g.ids.get? w | throw "missing pending successor"
      g := { g with arcs := g.arcs.push ⟨i, k, x.marks v [reply] w⟩ }
    i := i + 1
  let net : Net := ⟨g.todo.map (·, [reply]), g.arcs.toList⟩
  let (fair, order, proof) := solve x.conds (List.range net.nodes.size) net.arcs
  unless fair.isEmpty do throw "fair pending cycle"
  let some dead := net.finishBy (onward c.context) x order (proof 0) | throw "incomplete suffix"
  unless dead.arcs.length == g.arcs.size do throw "inconsistent pending arcs"
  return (net.nodes.size, dead)

/-- Check local duties on the original states, including raw starts and exits.
Only the live duties need products, in their original order. -/
private def liveDuties (c : ConfinedContext) (states : List V) (j : JudgedQ) :
    Except String (List (Form Nat)) := do
  unless j.duties.any (·.matter == .live) do throw "expected live duties"
  let all := Thunk.mk fun _ => build states
  let mut live := []
  for duty in j.duties do
    match duty with
    | .live p => live := p :: live
    | _ => unless c.owes j all.get duty do throw "unmet state or step duty"
  return live.reverse

/-- Charge all conjuncts and binder instances of one occurrence together.
The full safety table and continuation witnesses are shared. -/
def responsesQ (c : ConfinedContext) (states : List V) (j : JudgedQ) (nodes arcs : Nat) :
    Except String (List Dead) := do
  let live ← liveDuties c states j
  let mut remaining := nodes
  let mut left := arcs
  let mut proofs := []
  for p in live do
    let (count, dead) ← pendingQ c states j p remaining left
    remaining := remaining - count
    left := left - dead.arcs.length
    proofs := dead :: proofs
  return proofs.reverse

/-- If even the pending states are too numerous, try the ordinary response
quotient on admitted moves. Each instance pays for all its classes and
product arcs. Only the kernel's concrete rows establish the result. -/
def groupedResponsesQ (c : ConfinedContext) (states : List V) (j : JudgedQ) (nodes arcs : Nat) :
    Option (List Dead) := do
  -- Check the whole occurrence before building the graph.
  let replies ← (liveDuties c states j).toOption
  guard (replies.all fun p => (Linear.responseGoal p).isSome)
  let space ← Linear.spaceOf c.strict states (onward c.context)
  let mut remaining := nodes
  let mut left := arcs
  let mut proofs : List Dead := []
  for p in replies do
    let (count, proof) ← Linear.responseProduct c.strict space .leaf (j.about p) p remaining
    guard (proof.arcs.length ≤ left)
    remaining := remaining - count
    left := left - proof.arcs.length
    proofs := ⟨proof.nodes, proof.arcs, proof.empty, true⟩ :: proofs
  return proofs.reverse

private def productQ (c : ConfinedContext) (j : JudgedQ) (p : Form Nat) (f : Plain) (initial : List V)
    (suffix : Bool) : Except (Option (Loop V)) Dead := do
  let x := c.product (j.about p) f
  let step := onward c.context
  let starts := initial.flatMap fun v =>
    ((vectors x.bodies.length).filter fun bs =>
      viable (x.values · v) x.bodies bs && !f.value (x.values · v) x.bodies bs).map (v, ·)
  let n := unfoldBy step x starts
  let (fair, order, e) := solve x.conds (List.range n.nodes.size) n.arcs
  if fair.isEmpty then return ← (n.finishBy step x order (e 0)).elim (.error none) .ok
  -- A suffix need not start in an initial state. Find any counterexample from the admitted starts instead.
  if suffix then throw none
  let begins := (List.range n.nodes.size).filter fun i => match n.nodes[i]? with
    | some (v, bs) => starts.any fun (w, cs) => v.same w && bs == cs
    | none => false
  let lassos := (fair.filterMap (lassoIn x.conds n begins)).filter (c.refutes j) |>.map (shorten (c.refutes j))
  let size := fun (l : Loop V) => l.states.length
  match lassos with
  | l :: ls => .error (some (ls.foldl (fun a b => if size b < size a then b else a) l))
  | [] => .error none

/-- Try to exclude a bad suffix before building the product from admitted starts. -/
def liveQ (c : ConfinedContext) (states : List V) (j : JudgedQ) (p : Form Nat) : Except (Option (Loop V)) Dead := do
  if let .always f := p.plain then
    if let .ok d := productQ c j p f states true then return d
  productQ c j p p.plain (c.base.starts.filter (admitted c.context none)) false

/-- The first trace in the order of the engine on which a part fails that is about a state or a step. -/
def exitOf (c : ConfinedContext) (t : Trails) (j : JudgedQ) : Option (List V) :=
  if j.duties.all (·.matter == .live) then none else
  (visited c.context t).find? fun tr => j.duties.any (j.fails tr) && c.breaks j tr

def judgeQ (c : ConfinedContext) (t : Trails) (states : List V) (ways : Except (V × Option Dead) (Map Way)) (j : JudgedQ) :
    FoundQ :=
  match exitOf c t j with
  | some tr => .broken tr
  | none =>
    let lives := j.duties.filterMap fun | .live p => some (liveQ c states j p) | _ => none
    match lives.findSome? fun | .error (some l) => some l | _ => none with
    | some l => .refuted l
    | none => match ways, lives.mapM (·.toOption) with
      | .error _, some _ => .unclosed
      | _, none => .undefined
      | .ok ways, some dead =>
        let p : KeptQ := ⟨ways, dead⟩
        if provesQ c j.at_ (build states) p then .holds p else .undefined

def matterText : Matter → String
  | .initial => "initial"
  | .invariant => "invariant"
  | .step => "step"
  | .live => "live"

def askedQText : AskedQ → String
  | .selected ps => "selected " ++ String.intercalate "," (ps.map matterText)
  | .free => "free"
  | .reduced => "reduced"
  | .unfair g => s!"unfair ({gapText g})"
  | .viewed ks => "viewed " ++ String.intercalate "," (ks.map occurrenceKey)
  | .vacant ks => "vacant " ++ String.intercalate "," (ks.map occurrenceKey)
  | .unsupported g => s!"unsupported ({gapText g})"

/-- `search <graph> <model> <limit> <certificate>` prints the properties with what becomes of each, and one tab-separated line for
each judged one. It exits with 0 only if every judged property has a trace, a lasso or a proof. A model that fails a state, a
step or a refinement has that failure, and no property is judged. -/
def mainQ (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readQ (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.standings do IO.println s!"property\t{occurrenceKey k}\t{askedQText s}"
  let states ← match exploreR c.refined limit.toNat! with
    | .closed vs => pure vs
    | .state _ _ => IO.println "older\tstate"; return 1
    | .property _ _ => IO.println "older\tstep"; return 1
    | .refinement _ _ => IO.println "older\trefinement"; return 1
    | .hidden _ => IO.println "older\thidden"; return 1
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
  IO.println s!"states\t{states.length}"
  let t := trails c.context
  let ways := waysQ c states
  let mut entries : List (String × Json) := []
  let mut code := 0
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judgeQ c t states ways j with
    | .holds p =>
      entries := entries ++ [(key, .mkObj [("kept", p.toJson)])]
      IO.println s!"holds\t{key}"
    | .broken tr =>
      entries := entries ++ [(key, .mkObj [("trace", traceJson tr)])]
      IO.println s!"broken\t{key}\t{tr.length}"
    | .refuted l =>
      entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]
      let ending := match l.ending with | .stutters => "stutters" | .back to => s!"back {to}"
      IO.println s!"refuted\t{key}\t{l.states.length}\t{ending}"
    | .undefined => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
  let stuck := match ways with
    | .error (v, some d) => [("stuck", Json.mkObj [("trace", traceJson (t.to v)), ("dead", d.toJson)])]
    | _ => []
  IO.FS.writeFile out ((Json.mkObj ([("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("properties", .mkObj entries)] ++ stuck)).compress ++ "\n")
  return code

end F0.V11.Search

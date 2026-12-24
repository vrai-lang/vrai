import V11RefineSearch
import V11TemporalQuote

/-!
# Untrusted search for temporal properties

Finds the reachable states with `V11RefineSearch`, and then for each judged property a fair lasso that breaks it, or
a proof for `holds_of`. Both come from the strongly connected components of the same product that the kernel
computes. A component that fails a strong condition is not given up: it is searched again without the arcs that
the condition forbids.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open SourceSem (Res)
open Lean (Json)

/-! ## Graphs -/

abbrev Next := Std.HashMap Nat (List Nat)

def nextOf (arcs : List Arc) (src dst : Arc → Nat) : Next :=
  arcs.foldl (fun m a => m.insert (src a) (dst a :: m.getD (src a) [])) ∅

partial def visit (next : Next) (st : Std.HashSet Nat × List Nat) (v : Nat) : Std.HashSet Nat × List Nat :=
  if st.1.contains v then st else
  let (seen, out) := (next.getD v []).foldl (visit next) (st.1.insert v, st.2)
  (seen, v :: out)

/-- The strongly connected components. No arc goes from one to a later one. -/
def components (nodes : List Nat) (arcs : List Arc) : List (List Nat) :=
  let order := (nodes.foldl (visit (nextOf arcs (·.src) (·.dst))) (∅, [])).2
  let back := nextOf arcs (·.dst) (·.src)
  (order.foldl (fun (seen, out) v =>
    if seen.contains v then (seen, out) else
    let (seen, comp) := visit back (seen, []) v
    (seen, comp :: out)) ((∅ : Std.HashSet Nat), [])).2

/-- Nodes in the order of their numbers, and a proof for them once the first number is known. -/
abbrev Piece := List Nat × (Nat → Empty)

partial def join : List Piece → Piece
  | [] => ([], fun _ => .done)
  | [p] => p
  | ps =>
    let n := ps.length / 2
    let (a, low) := join (ps.take n)
    let (b, high) := join (ps.drop n)
    (a ++ b, fun k => .split (k + a.length) (low k) (high (k + a.length)))

/-- The components that a fair run may stay in, each with its arcs. If there are none, the piece is a proof. -/
partial def solve (cs : List Cond) (nodes : List Nat) (arcs : List Arc) : List (List Arc) × Piece :=
  let parts : List (List (List Arc) × Piece) := (components nodes arcs).map fun comp =>
    let inside := Std.HashSet.ofList comp
    let arcs := arcs.filter fun a => inside.contains a.src && inside.contains a.dst
    if arcs.isEmpty then ([], (comp, fun _ => .done)) else
    let met : Cond → Bool
      | .often c => arcs.any (·.has c)
      | .strong i t => arcs.any (·.has t) || arcs.all (·.has i)
    match cs.find? (!met ·) with
    | none => ([arcs], (comp, fun _ => .done))
    | some (.often c) => ([], (comp, fun _ => .often c))
    | some (.strong i t) =>
      let (fair, order, p) := solve cs comp (arcs.filter (·.has i))
      (fair, order, fun k => .strong i t (p k))
  (parts.flatMap (·.1), join (parts.map (·.2)))

/-- A shortest way from one of the nodes to a goal, with both ends. -/
partial def route (arcs : List Arc) (from_ : List Nat) (goal : Nat → Bool) : Option (List Nat) :=
  let next := nextOf arcs (·.src) (·.dst)
  let rec go (seen : Std.HashMap Nat (Option Nat)) : List Nat → List Nat → Option (List Nat)
    | [], [] => none
    | [], later => go seen later.reverse []
    | v :: now, later =>
      if goal v then some (back seen [] v) else
      let (seen, later) := (next.getD v []).foldl (fun (seen, later) w =>
        if seen.contains w then (seen, later) else (seen.insert w (some v), w :: later)) (seen, later)
      go seen now later
  go (from_.foldl (fun m v => m.insert v none) ∅) from_ []
where
  back (seen : Std.HashMap Nat (Option Nat)) (out : List Nat) (v : Nat) : List Nat :=
    match (seen.get? v).join with
    | some w => back seen (v :: out) w
    | none => v :: out

/-- A closed walk from `h` through a fair component that meets every condition, without its last node. -/
def tour (cs : List Cond) (arcs : List Arc) (h : Nat) : Option (List Nat) := do
  let wants := cs.filterMap fun
    | .often c => arcs.find? (·.has c)
    | .strong _ t => arcs.find? (·.has t)
  let wants := if wants.isEmpty then (arcs.find? (·.src == h)).toList else wants
  let (at_, walk) ← wants.foldlM (fun (at_, walk) a => do
    pure (a.dst, walk ++ (← route arcs [at_] (· == a.src)))) (h, [])
  pure (walk ++ (← route arcs [at_] (· == h)).dropLast)

/-! ## The product -/

/-- The nodes in the order of their first numbers, and the arcs between them. -/
structure Net where
  nodes : Array (V × List Bool)
  arcs : List Arc
  deriving Inhabited

partial def unfoldAll (x : Product) (starts : List (V × List Bool)) : Net :=
  go (starts.foldl add (#[], ∅)) 0 []
where
  add (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (n : V × List Bool) :=
    let rows := st.2.getD n.1 []
    if rows.any (·.1 == n.2) then st else (st.1.push n, st.2.insert n.1 ((n.2, st.1.size) :: rows))
  go (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (i : Nat) (arcs : List Arc) : Net :=
    match st.1[i]? with
    | none => ⟨st.1, arcs.reverse⟩
    | some (v, bs) =>
      let next := (v :: legal.steps x.context.base v).flatMap fun w =>
        ((vectors x.bodies.length).filter fun cs =>
          carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs).map (w, ·)
      let st := next.foldl add st
      let arcs := next.foldl (fun arcs (w, cs) =>
        match (st.2.getD w []).find? (·.1 == cs) with
        | some (_, k) => ⟨i, k, x.marks v bs w⟩ :: arcs
        | none => arcs) arcs
      go st (i + 1) arcs

/-- The nodes with their numbers, and the arcs as the kernel computes them. -/
def Net.finish (x : Product) (n : Net) (order : List Nat) : Option (Nodes × List Arc) := do
  let rows := (order.zipIdx).foldl (fun m (old, new) =>
    match n.nodes[old]? with
    | some (v, bs) => m.insert v ((bs, new) :: m.getD v [])
    | none => m) (∅ : Std.TreeMap V (List (List Bool × Nat)) V.cmp)
  let nodes := treeOf rows.toList
  pure (nodes, ← x.arcs nodes)

def netStates (n : Net) (is : List Nat) : List V := is.filterMap fun i => (n.nodes[i]?).map (·.1)

/-! ## Lassos -/

/-- The same behavior with the loop entered as early as possible. -/
partial def early (l : Loop V) : Loop V :=
  match l.stem.reverse, l.cycle.reverse with
  | v :: stem, w :: rest => if v.same w then early ⟨stem.reverse, w, rest.reverse⟩ else l
  | _, _ => l

/-- Leaves out states as long as the lasso stays good. -/
partial def shorten (good : Loop V → Bool) (l : Loop V) : Loop V :=
  let l := early l
  let stems := (List.range l.stem.length).map fun i => { l with stem := l.stem.eraseIdx i }
  let loops := (List.range l.cycle.length).filterMap fun i => match l.cycle.eraseIdx i with
    | [] => none
    | h :: t => some { l with head := h, tail := t }
  match (stems ++ loops).find? good with
  | some l => shorten good l
  | none => l

def lassoIn (cs : List Cond) (n : Net) (starts : List Nat) (arcs : List Arc) : Option (Loop V) := do
  let inside := Std.HashSet.ofList (arcs.map (·.src))
  let path ← route n.arcs starts inside.contains
  let h ← path.getLast?
  match netStates n (← tour cs arcs h) with
  | [] => none
  | v :: vs => pure ⟨netStates n path.dropLast, v, vs⟩

/-! ## Answers -/

inductive FoundT where
  | holds (p : Proof)
  | refuted (l : Loop V)
  /-- A fault or a gap of a predicate or an action. -/
  | undefined (at_ : V)
  /-- The property holds of every fair behavior, but none goes on from a state. -/
  | unclosed
  | failed (why : String)

/-- A way for every state, or a state without one and why. -/
def waysOf (c : TemporalContext) (states : List V) : Except (V × Option Proof) (Map Way) :=
  let x := c.bare
  let n := unfoldAll x (states.map (·, []))
  let (fair, _) := solve x.conds (List.range n.nodes.size) n.arcs
  let loops := fair.filterMap fun arcs => do
    let l ← lassoIn x.conds { n with arcs } (arcs.map (·.src)) arcs
    pure (shorten c.fairly l)
  let steps := states.flatMap fun v => (legal.steps c.base v).map (v, ·)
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
    let n := unfoldAll x [(v, [])]
    let (_, order, p) := solve x.conds (List.range n.nodes.size) n.arcs
    .error (v, (n.finish x order).map fun (nodes, arcs) => ⟨.leaf, nodes, arcs, p 0⟩)

def judge (c : TemporalContext) (states : List V) (ways : Except (V × Option Proof) (Map Way)) (j : JudgedT) : FoundT :=
  match states.find? (!c.answered j ·) with
  | some v => .undefined v
  | none =>
    let x := c.product j
    let f := j.form.plain
    let starts := c.base.starts.flatMap fun v => ((vectors x.bodies.length).filter fun bs =>
      viable (x.values · v) x.bodies bs && !f.value (x.values · v) x.bodies bs).map (v, ·)
    let n := unfoldAll x starts
    let (fair, order, p) := solve x.conds (List.range n.nodes.size) n.arcs
    let begins := (List.range n.nodes.size).filter fun i => match n.nodes[i]? with
      | some (v, bs) => starts.any fun (w, cs) => v.same w && bs == cs
      | none => false
    let lassos := (fair.filterMap (lassoIn x.conds n begins)).filter (c.refutes j) |>.map (shorten (c.refutes j))
    let size := fun (l : Loop V) => l.states.length
    match lassos with
    | l :: ls => .refuted (ls.foldl (fun a b => if size b < size a then b else a) l)
    | [] =>
      if !fair.isEmpty then .failed "a fair component without a lasso" else
      match ways, n.finish x order with
      | .error _, _ => .unclosed
      | _, none => .failed "the product is not closed"
      | .ok ways, some (nodes, arcs) => .holds ⟨ways, nodes, arcs, p 0⟩

/-- The reachable states with their paths, the last found first. -/
partial def pathsOf (p : Program) : List (V × Option V) :=
  let add := fun (st : List (V × Option V) × Std.TreeMap V Unit V.cmp × List V) (from_ : Option V) (v : V) =>
    if st.2.1.contains v then st else ((v, from_) :: st.1, st.2.1.insert v (), v :: st.2.2)
  let rec go (st : List (V × Option V) × Std.TreeMap V Unit V.cmp × List V) : List V → List (V × Option V)
    | [] => if st.2.2.isEmpty then st.1 else go (st.1, st.2.1, []) st.2.2.reverse
    | v :: rest => go ((legal.steps p v).foldl (add · (some v)) st) rest
  go (p.starts.foldl (add · none) ([], ∅, [])) []

def askedText : AskedT → String
  | .selected ps => "selected " ++ String.intercalate "," (ps.map fun
    | .initial => "initial" | .invariant => "invariant" | .live => "live")
  | .constrained => "constrained"
  | .reduced => "reduced"
  | .unfair g => s!"unfair ({gapText g})"
  | .unsupported g => s!"unsupported ({gapText g})"

/-- `search <graph> <model> <limit> <certificate>` prints the properties with what becomes of each, and one
tab-separated line for each judged one. It exits with 0 only if every judged property has a lasso or a proof. A
model that fails a state, a step or a refinement has that failure, and no property is judged. -/
def mainT (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readT (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.standings do IO.println s!"property\t{occurrenceKey k}\t{askedText s}"
  for k in c.fairness.clauses do IO.println s!"fairness\t{if k.strong then "strong" else "weak"}\t{k.act}"
  let states ← match exploreR c.refined limit.toNat! with
    | .closed vs => pure vs
    | .state _ _ => IO.println "older\tstate"; return 1
    | .property _ _ => IO.println "older\tstep"; return 1
    | .refinement _ _ => IO.println "older\trefinement"; return 1
    | .hidden _ => IO.println "older\thidden"; return 1
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
  IO.println s!"states\t{states.length}"
  let ways := waysOf c states
  let mut entries : List (String × Json) := []
  let mut code := 0
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judge c states ways j with
    | .holds p =>
      entries := entries ++ [(key, .mkObj [("proof", p.toJson)])]
      IO.println s!"holds\t{key}\t{(p.nodes.toList.flatMap (·.2)).length}\t{p.arcs.length}"
    | .refuted l =>
      entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]
      let ending := match l.ending with | .stutters => "stutters" | .back to => s!"back {to}"
      IO.println s!"refuted\t{key}\t{l.states.length}\t{ending}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  let stuck := match ways with
    | .error (v, some p) => [("stuck", Json.mkObj [("state", v.toJson), ("proof", p.toJson)])]
    | _ => []
  let paths := (pathsOf c.base).map fun (v, from_) =>
    Json.arr #[v.toJson, match from_ with | none => .null | some w => .arr #[w.toJson]]
  IO.FS.writeFile out ((Json.mkObj ([("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("paths", .arr paths.toArray),
    ("properties", .mkObj entries)] ++ stuck)).compress ++ "\n")
  return code

end F0.V11.Search

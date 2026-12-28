import V11TwoFamily
import V11TwoCert
import V11TemporalSearch

/-!
# Untrusted search for properties with binders and predicates of a step

The product of `V11TemporalSearch`, with an arc asking its predicates at the history of its two states. The components,
the lassos and the certificate file are its own.

Nothing here is imported by a proof, and what it writes is checked again.

With `nostutter` the search leaves the stutters out of the product. That is wrong, and it is for a control only: such a
search finds a proof of a property that fails on a stutter, and the kernel must refuse it.
-/

namespace F0.V11.Search
open Lean (Json)

/-- What the search finds of a judged property. -/
inductive FoundTwo where
  | holds (parts : List Proof)
  | refuted (l : Loop V)
  | undefined (v : V)
  | unclosed
  | failed (why : String)

/-- The most temporal operators of one conjunct that the search tries. A product has two guesses for each at each
state, so one with more is beyond the budget here and the property stays open. -/
def operatorLimit : Nat := 12

partial def unfoldTwo (c : TwoContext) (j : JudgedTwo) (ps : List Plain) (stutters : Bool)
    (starts : List (V × List Bool)) : Net :=
  go (starts.foldl add (#[], ∅)) 0 []
where
  add (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (n : V × List Bool) :=
    let rows := st.2.getD n.1 []
    if rows.any (·.1 == n.2) then st else (st.1.push n, st.2.insert n.1 ((n.2, st.1.size) :: rows))
  go (st : Array (V × List Bool) × Std.TreeMap V (List (List Bool × Nat)) V.cmp) (i : Nat) (arcs : List Arc) : Net :=
    match st.1[i]? with
    | none => ⟨st.1, arcs.reverse⟩
    | some (v, bs) =>
      let onward := (c.base.movesWithStutter v).filter fun w => stutters || !w.same v
      let next := onward.flatMap fun w =>
        ((vectors ps.length).filter fun cs => carries (j.reads · (.list [v, w])) ps bs cs).map (w, ·)
      let st := next.foldl add st
      let arcs := next.foldl (fun arcs (w, cs) =>
        match (st.2.getD w []).find? (·.1 == cs) with
        | some (_, k) => ⟨i, k, c.marks j ps v bs w⟩ :: arcs
        | none => arcs) arcs
      go st (i + 1) arcs

/-- The product of one conjunct: a lasso that breaks the whole property, or a proof of the conjunct. -/
def judgePart (c : TwoContext) (ways : Except (V × Option Proof) (Map Way)) (stutters : Bool) (j : JudgedTwo)
    (f : Form Nat) : FoundTwo :=
  let ps := f.plain.bodies
  if operatorLimit < ps.length then .failed s!"{ps.length} temporal operators in one conjunct" else
  let conds := c.conds ps
  let starts := c.base.starts.flatMap fun v => ((vectors ps.length).filter fun bs =>
    (c.base.movesWithStutter v).any fun w => !f.plain.value (j.reads · (.list [v, w])) ps bs).map (v, ·)
  let n := unfoldTwo c j ps stutters starts
  let (fair, order, p) := solve conds (List.range n.nodes.size) n.arcs
  let begins := (List.range n.nodes.size).filter fun i => match n.nodes[i]? with
    | some (v, bs) => starts.any fun (w, cs) => v.same w && bs == cs
    | none => false
  let lassos := (fair.filterMap (lassoIn conds n begins)).filter (c.refutes j) |>.map (shorten (c.refutes j))
  let size := fun (l : Loop V) => l.states.length
  match lassos with
  | l :: ls => .refuted (ls.foldl (fun a b => if size b < size a then b else a) l)
  | [] =>
    if !fair.isEmpty then .failed "a fair component without a lasso" else
    match ways with
    | .error _ => .unclosed
    | .ok ways =>
      let rows := (order.zipIdx).foldl (fun m (old, new) => match n.nodes[old]? with
        | some (v, bs) => m.insert v ((bs, new) :: m.getD v [])
        | none => m) (∅ : Std.TreeMap V (List (List Bool × Nat)) V.cmp)
      let nodes := treeOf rows.toList
      -- The arcs as the kernel computes them. Without stutters the search gives its own, which the kernel refuses.
      let arcs := if stutters then c.arcs j f nodes else
        some (n.arcs.map fun a => ⟨order.idxOf a.src, order.idxOf a.dst, a.marks⟩)
      match arcs with
      | none => .failed "the product is not closed"
      | some arcs => .holds [⟨ways, nodes, arcs, p 0⟩]

def judgeTwo (c : TwoContext) (states : List V) (ways : Except (V × Option Proof) (Map Way)) (stutters : Bool)
    (j : JudgedTwo) : FoundTwo :=
  match states.find? (!c.answered j ·) with
  | some v => .undefined v
  | none =>
    -- A lasso of any conjunct is one of the property, so a later one is looked at after one that stays open.
    let found := j.form.conjuncts.map (judgePart c ways stutters j)
    match found.findSome? fun | .refuted l => some l | _ => none with
    | some l => .refuted l
    | none =>
      match found.find? fun | .holds _ => false | _ => true with
      | some open_ => open_
      | none =>
        let parts := found.flatMap fun | .holds ps => ps | _ => []
        -- Only the first proof keeps the ways.
        .holds (match parts with | p :: ps => p :: ps.map fun q => { q with ways := .leaf } | [] => [])

/-- Why each property that stays unsupported is not read here either, as `pairing` would find it. -/
def unreadWhy (g : Surface.Graph) (m : String) : List (Occurrence × String) :=
  match answers g m, prepare g m with
  | .ok (_, as), .ok (plan, _) => match scene plan m with
    | .ok (env, defs, owner) => match declAt env owner with
      | some state => (as.filter (·.unread)).filterMap fun a => match judgedOfTwo env defs state a.query with
        | .error why => some (a.query.at_, gapText why)
        | .ok _ => none
      | none => []
    | _ => []
  | _, _ => []

/-- `search replay <graph> <model> <lassos>`: is each lasso one that breaks its property? The file is a list of objects
with a `key` and a `lasso`. It is for comparing with the engine, and prints `replayed`, the key and the answer. -/
def replayTwo (read : Surface.Graph → String → Except Refusal TwoContext) (graph model file : String) : IO UInt32 := do
  let c ← match read (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let .arr items := j | throw (.userError "lassos")
  for item in items do
    let key ← IO.ofExcept (item.getObjValAs? String "key")
    let l ← IO.ofExcept (item.getObjVal? "lasso" >>= Loop.ofJson)
    match c.judged.find? fun q => occurrenceKey q.at_ == key with
    | some q => IO.println s!"replayed\t{key}\t{c.refutes q l}"
    | none =>
      match c.temporal.judged.find? fun q => occurrenceKey q.at_ == key with
      | some q => IO.println s!"replayed\t{key}\t{c.temporal.refutes q l}"
      | none => IO.println s!"replayed\t{key}\tunread"
  return 0

/-- `search <graph> <model> <limit> <certificate> [nostutter|siblings]`, as `mainT`. It prints a line `paired` for
each property judged here. Only the standalone request asks for older properties alongside them. -/
def searchTwo (family : Bool) (args : List String) : IO UInt32 := do
  let read := if family then readFamilyTwo else readTwo
  if let ["replay", graph, model, file] := args then return ← replayTwo read graph model file
  let (args, stutters, siblings) := match args with
    | [a, b, c, d, "nostutter"] => ([a, b, c, d], false, false)
    | [a, b, c, d, "siblings"] => ([a, b, c, d], true, true)
    | _ => (args, true, false)
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate [nostutter]")
  let g ← graphFile graph
  let c ← match read g model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  -- A request may need the expansion of a family of fair actions. Select
  -- the entire context together, never individual instances for a property.
  let (family, c) ←
    if siblings && !family && c.judged.isEmpty &&
        c.temporal.standings.any (fun | (_, .unfair _) => true | _ => false) then
      match readFamilyTwo g model with
      | .ok expanded =>
        if expanded.judged.isEmpty then pure (false, c) else pure (true, expanded)
      | .error _ => pure (false, c)
    else pure (family, c)
  if family && siblings then IO.println "reader\tfamily"
  for (k, s) in c.temporal.standings do IO.println s!"property\t{occurrenceKey k}\t{askedText s}"
  unless family do
    for (k, why) in unreadWhy g model do IO.println s!"unread\t{occurrenceKey k}\t{why}"
  for j in c.judged do IO.println s!"paired\t{occurrenceKey j.at_}\t{j.atoms.length}"
  if c.judged.isEmpty then return 0
  let states ← match exploreR c.temporal.refined limit.toNat! with
    | .closed vs => pure vs
    | .state _ _ => IO.println "older\tstate"; return 1
    | .property _ _ => IO.println "older\tstep"; return 1
    | .refinement _ _ => IO.println "older\trefinement"; return 1
    | .hidden _ => IO.println "older\thidden"; return 1
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
  IO.println s!"states\t{states.length}"
  let ways := waysOf c.temporal states
  let mut entries : List (String × Json) := []
  let mut code := 0
  let mut refuted := false
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judgeTwo c states ways stutters j with
    | .holds ps =>
      entries := entries ++ [(key, .mkObj [("proofs", .arr (ps.map Proof.toJson).toArray)])]
      let nodes := (ps.map fun p => (p.nodes.toList.flatMap (·.2)).length).sum
      IO.println s!"holds\t{key}\t{ps.length}\t{nodes}\t{(ps.map (·.arcs.length)).sum}"
    | .refuted l =>
      refuted := true
      entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]
      let ending := match l.ending with | .stutters => "stutters" | .back to => s!"back {to}"
      IO.println s!"refuted\t{key}\t{l.states.length}\t{ending}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  -- The two readers share a transition system and disjoint occurrences. Reuse
  -- the closure and fairness witnesses, but keep each reader's proof format.
  if siblings && (family || !refuted) && !entries.isEmpty then
    for j in c.temporal.judged do
      let key := occurrenceKey j.at_
      if family then IO.println s!"sibling\t{key}"
      if operatorLimit < j.form.plain.bodies.length then
        IO.println s!"failed\t{key}\ttemporal operator limit"
        code := 1
        continue
      match judge c.temporal states ways j with
      | .holds p =>
        entries := entries ++ [(key, .mkObj [("proof", p.toJson)])]
        IO.println s!"holdsT\t{key}"
      | .refuted l =>
        entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]
        IO.println s!"refutedT\t{key}"
        unless family do break
      | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
      | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
      | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  let paths := (pathsOf c.base).map fun (v, from_) =>
    Json.arr #[v.toJson, match from_ with | none => .null | some w => .arr #[w.toJson]]
  IO.FS.writeFile out ((Json.mkObj [("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("paths", .arr paths.toArray),
    ("properties", .mkObj entries)]).compress ++ "\n")
  return code

def mainTwo := searchTwo false

end F0.V11.Search

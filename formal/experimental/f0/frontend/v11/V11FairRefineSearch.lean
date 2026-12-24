import V11TemporalSearch
import V11FairRefineQuote

/-!
# Untrusted search for fair refinements

Finds the reachable states with `V11RefineSearch`, with every judged request, and then for each fair one a lasso that
does not keep a clause of the spec, or a proof for `holdsF_of`. Both come from the strongly connected components of
the steps that do not take the action of the clause.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open SourceSem (Res)
open Lean (Json)

inductive FoundF where
  | holds (p : FairProof)
  /-- The clause by its place among the instances. -/
  | refuted (i : Nat) (l : Loop V)
  /-- A fault or a gap of the map or of an action of a fairness. -/
  | undefined (at_ : V)
  /-- Every fair behavior keeps every clause, but none goes on from a state. -/
  | unclosed
  | failed (why : String)

def okOr {α} (d : α) : Res α → α
  | .ok a => a
  | _ => d

def judgeF (c : FairContext) (states : List V) (ways : Except (V × Option Proof) (Map Way)) (f : FairRefined) :
    FoundF := Id.run do
  let goals := f.goals.fairness
  let model := c.model.fairness
  let answers := fun v => model.answered v && f.refined.sees v && goals.answered (f.refined.seen v)
  if let some v := states.find? (!answers ·) then
    return .undefined v
  let nodes := (states.map fun v => (v, ([] : List Bool))).toArray
  let place : Std.TreeMap V Nat V.cmp := states.zipIdx.foldl (fun m (v, i) => m.insert v i) ∅
  let data := states.map fun v => (v, f.refined.seen v, legal.steps c.program v,
    model.clauses.map fun k => okOr [] (model.changes k v))
  let images : Std.TreeMap V (List (List V)) V.cmp := data.foldl (fun m (_, a, _) =>
    if m.contains a then m else m.insert a (goals.clauses.map fun k => okOr [] (goals.changes k a))) ∅
  let whole := data.flatMap fun (v, _, next, _) => (v :: next).filterMap fun w => do
    pure (Arc.mk (← place.get? v) (← place.get? w) [])
  let starts := c.program.starts.filterMap place.get?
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
    let (fair, order, p) := solve conds (List.range nodes.size) stays
    let lassos := (fair.filterMap (lassoIn conds ⟨nodes, whole⟩ starts)).filter (c.refutes f k)
      |>.map (shorten (c.refutes f k))
    let size := fun (l : Loop V) => l.states.length
    match lassos with
    | l :: ls => return .refuted j (ls.foldl (fun a b => if size b < size a then b else a) l)
    | [] => if !fair.isEmpty then return .failed "a fair component without a lasso"
    numbers := numbers ++ [Std.HashMap.ofList order.zipIdx]
    pieces := pieces ++ [p 0]
  let .ok ways := ways | return .unclosed
  let stations := treeOf ((data.zipIdx.map fun ((v, a, next, taken), i) =>
    (v, Station.mk (numbers.map (·.getD i 0)) a next taken)).mergeSort fun a b => (V.cmp a.1 b.1).isLE)
  let p : FairProof := ⟨ways, stations, treeOf images.toList, []⟩
  let mut graphs := []
  for ((k, j), e) in goals.clauses.zipIdx.zip pieces do
    let some arcs := p.arcs c j k.strong | return .failed "the graph is not closed"
    graphs := graphs ++ [(arcs, e)]
  return .holds { p with graphs }

partial def valueText : V → String
  | .bool b => toString b
  | .int z => toString z
  | .con i [] => s!"#{i}"
  | .con i vs => s!"#{i}({String.intercalate "," (vs.map valueText)})"
  | .list vs => s!"[{String.intercalate "," (vs.map valueText)}]"

def instanceText (i : Instance) : String :=
  s!"{if i.strong then "strong" else "weak"} {occurrenceKey i.at_}" ++
    String.join ((i.names.zip i.values).map fun (x, v) => s!" {x}={valueText v}")

def owedText : Owed → String
  | .plain s => "plain " ++ standingText s
  | .selected _ => "selected"
  | .vacant ks => "vacant " ++ String.intercalate "," (ks.map occurrenceKey)
  | .constrained => "constrained"
  | .reduced => "reduced"
  | .unfair g => s!"unfair ({gapText g})"
  | .unsupported g => s!"unsupported ({gapText g})"

/-- `search <graph> <model> <limit> <certificate>` prints the requests with what becomes of each, every instance of the
fairness of the model and of the specs, and one tab-separated line for each judged fair request. It exits with 0
only if every one of them has a lasso or a proof. A model that fails a state or a step property has that failure,
and no request is judged. -/
def mainF (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readF (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.standings do IO.println s!"request\t{occurrenceKey k}\t{owedText s}"
  for i in c.model.instances do IO.println s!"fairness\t{instanceText i}"
  for k in c.model.vacant do IO.println s!"no instance\t{occurrenceKey k}"
  for f in c.judged do for i in f.goals.instances do
    IO.println s!"goal\t{occurrenceKey f.refined.at_}\t{instanceText i}"
  let write := fun (states trace : List V) (more entries : List (String × Json)) =>
    IO.FS.writeFile out ((Json.mkObj ([("policy", Json.str policy), ("model", .str model), ("failure", .null),
      ("states", .arr (states.map V.toJson).toArray), ("trace", .arr (trace.map V.toJson).toArray),
      ("requests", .mkObj entries)] ++ more)).compress ++ "\n")
  let states ← match exploreR c.whole limit.toNat! with
    | .closed vs => pure vs
    | .refinement tr f =>
      write [] tr [] []
      let kind := match f with | .start _ => "start" | .step _ => "step"
      IO.println s!"violation\t{occurrenceKey f.at_}\t{kind}\t{tr.length}"
      return 0
    | .state _ _ => IO.println "older\tstate"; return 1
    | .property _ _ => IO.println "older\tstep"; return 1
    | .hidden _ => IO.println "older\thidden"; return 1
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
  IO.println s!"states\t{states.length}"
  let ways := waysOf c.temporal states
  let mut entries : List (String × Json) := []
  let mut code := 0
  for f in c.judged do
    let key := occurrenceKey f.refined.at_
    match judgeF c states ways f with
    | .holds p =>
      entries := entries ++ [(key, .mkObj [("proof", p.toJson)])]
      let sizes := String.intercalate "," (p.graphs.map (toString ·.1.length))
      IO.println s!"holds\t{key}\t{p.images.toList.length}\t{sizes}"
    | .refuted i l =>
      entries := entries ++ [(key, .mkObj [("lasso", l.toJson), ("clause", .num i)])]
      let ending := match l.ending with | .stutters => "stutters" | .back to => s!"back {to}"
      IO.println s!"refuted\t{key}\t{i}\t{l.states.length}\t{ending}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  let stuck := match ways with
    | .error (v, some p) => [("stuck", Json.mkObj [("state", v.toJson), ("proof", p.toJson)])]
    | _ => []
  let paths := (pathsOf c.program).map fun (v, from_) =>
    Json.arr #[v.toJson, match from_ with | none => .null | some w => .arr #[w.toJson]]
  write states [] (("paths", .arr paths.toArray) :: stuck) entries
  return code

end F0.V11.Search

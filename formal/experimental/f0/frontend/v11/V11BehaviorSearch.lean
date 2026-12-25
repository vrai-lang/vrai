import V11FairRefineSearch
import V11BehaviorQuote

/-!
# Untrusted search for properties and fair requests under one fairness

Finds the reachable states once, with every judged request, and then asks `V11TemporalSearch` for each property and
`V11FairRefineSearch` for each fair request. Both see the same instances of the model's fairness.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open Lean (Json)

def endingText (l : Loop V) : String := match l.ending with
  | .stutters => "stutters"
  | .back to => s!"back {to}"

/-- `search <graph> <model> <limit> <certificate>` prints the properties and the requests with what becomes of each,
every instance of the fairness of the model and of the specs, and one tab-separated line for each that is judged. It
exits with 0 only if every one of them has a lasso or a proof. A model that fails a state or a step property has that
failure, and nothing is judged. -/
def mainB (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readB (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.asks do IO.println s!"property\t{occurrenceKey k}\t{askedText s}"
  for (k, s) in c.owes do IO.println s!"request\t{occurrenceKey k}\t{owedText s}"
  for i in c.model.expansion.instances do IO.println s!"fairness\t{instanceText i}"
  for k in c.model.expansion.vacant do IO.println s!"no instance\t{occurrenceKey k}"
  for k in c.model.views do IO.println s!"view\t{occurrenceKey k}"
  for f in c.goals do
    for i in f.goals.instances do IO.println s!"goal\t{occurrenceKey f.refined.at_}\t{instanceText i}"
    for k in f.views do IO.println s!"goal view\t{occurrenceKey f.refined.at_}\t{occurrenceKey k}"
  let write := fun (states trace : List V) (more props reqs : List (String × Json)) =>
    IO.FS.writeFile out ((Json.mkObj ([("policy", Json.str policy), ("model", .str model), ("failure", .null),
      ("states", .arr (states.map V.toJson).toArray), ("trace", .arr (trace.map V.toJson).toArray),
      ("properties", .mkObj props), ("requests", .mkObj reqs)] ++ more)).compress ++ "\n")
  let states ← match exploreR c.fair.whole limit.toNat! with
    | .closed vs => pure vs
    | .refinement tr f =>
      write [] tr [] [] []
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
  let mut props : List (String × Json) := []
  let mut reqs : List (String × Json) := []
  let mut code := 0
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judge c.temporal states ways j with
    | .holds p =>
      props := props ++ [(key, .mkObj [("proof", p.toJson)])]
      IO.println s!"holds\t{key}\t{(p.nodes.toList.flatMap (·.2)).length}\t{p.arcs.length}"
    | .refuted l =>
      props := props ++ [(key, .mkObj [("lasso", l.toJson)])]
      IO.println s!"refuted\t{key}\t{l.states.length}\t{endingText l}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  for f in c.goals do
    let key := occurrenceKey f.refined.at_
    match judgeF c.fair states ways f.fair with
    | .holds p =>
      reqs := reqs ++ [(key, .mkObj [("proof", p.toJson)])]
      let sizes := String.intercalate "," (p.graphs.map (toString ·.1.length))
      IO.println s!"holds\t{key}\t{p.images.toList.length}\t{sizes}"
    | .refuted i l =>
      reqs := reqs ++ [(key, .mkObj [("lasso", l.toJson), ("clause", .num i)])]
      IO.println s!"refuted\t{key}\t{i}\t{l.states.length}\t{endingText l}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .unclosed => IO.println s!"unclosed\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  let stuck := match ways with
    | .error (v, some p) => [("stuck", Json.mkObj [("state", v.toJson), ("proof", p.toJson)])]
    | _ => []
  let paths := (pathsOf c.program).map fun (v, from_) =>
    Json.arr #[v.toJson, match from_ with | none => .null | some w => .arr #[w.toJson]]
  write states [] (("paths", .arr paths.toArray) :: stuck) props reqs
  return code

end F0.V11.Search

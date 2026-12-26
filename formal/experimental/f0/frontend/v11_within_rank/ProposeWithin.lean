import Select
import WithinRank

/-! Untrusted search. Only admitted successors enter the graph. Fair marks come
from raw actions, including actions with no admitted successor. -/

namespace F0.V11.Search
open Lean (Json toJson)

def rankWithin (c : FairContext) (f : FairRefined) (states : List V) : IO Json := do
  let model := c.model.fairness
  let goals := f.goals.fairness
  let index : Std.TreeMap V Nat V.cmp := states.zipIdx.foldl (fun m (v, i) => m.insert v i) ∅
  let mut numbers := []
  let mut rules := #[]
  for k in goals.clauses do
    let edges := states.flatMap fun v =>
      let a := f.refined.seen v
      let idle := goals.idle k a
      (v :: onward c.base.steps.context v).filterMap fun w => do
        if goals.took k a (f.refined.seen w) || (!k.strong && idle) then none
        pure (Arc.mk (← index.get? v) (← index.get? w)
          (fairMarks model v w 0 model.clauses ++ if idle then [] else [enabledMark c]))
    let (fair, order, rule) := solve (condsOf c k.strong) (List.range states.length) edges
    unless fair.isEmpty do throw (.userError "no ranking for a fair request")
    numbers := numbers ++ [Std.HashMap.ofList order.zipIdx]
    rules := rules.push (rule 0).toJson
  let rows := states.zipIdx.map fun (v, i) => (v, numbers.map (·.getD i 0))
  return .mkObj [("numbers", (treeOf rows).toJson toJson), ("rules", .arr rules)]

def proposeWithin (args : List String) : IO Unit := do
  let [m] := args | throw (.userError "expected model")
  let some c := WithinRank.read (← graphFile "graph.json") m | throw (.userError "unsupported request")
  let .closed vs := exploreR c.whole Select.searchable | throw (.userError "no closed set")
  let states := vs.mergeSort fun a b => (a.cmp b).isLE
  let .ok ways := waysQ (WithinRank.confined c) states | throw (.userError "no fair continuation")
  let ranks ← c.judged.mapM fun f => rankWithin c f states
  let tree : Certificate := ⟨m, none, states⟩
  Select.write "cert.json" tree.toJson
  Select.write "evidence.json" (.mkObj [("ways", ways.toJson Way.toJson), ("ranks", .arr ranks.toArray)])

end F0.V11.Search

def main := F0.V11.Search.proposeWithin

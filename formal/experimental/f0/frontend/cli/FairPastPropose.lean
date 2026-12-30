import FairPastQuote
import V11PastSearch

/-! Produce data only. No search declaration or engine decoder enters the audited proof. -/
open Lean F0.V11 F0.V11.Search FairPastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

/-- Search only from the last actual sample. Preserve it exactly once, even when
the first transition of the independently chosen suffix is a stutter. -/
def extendPast (x : Input) (tr : List V) : Option (Loop V) := do
  let last ← tr.getLast?
  let p := x.context.bare
  let net := unfoldAll p [(last, [])]
  let (cycles, _) := solve p.conds (List.range net.nodes.size) net.arcs
  cycles.findSome? fun arcs => do
    let tail ← lassoIn p.conds net [0] arcs
    let l := { tail with stem := tr.dropLast ++ tail.stem }
    guard (replay x tr (tr.length - 1) l)
    pure l

run_cmd do
  let model ← IO.FS.readFile "model"
  let g ← graphFile "graph.json"
  let some x := readFair g model | throwError "unsupported fair past query"
  let some limit := (← IO.FS.readFile "limit").toNat? | throwError "missing state bound"
  let .closed states := exploreR x.context.refined limit | throwError "graph incomplete"
  let all := F0.V11.build states
  unless states.length ≤ limit ∧ complete x all do throwError "incomplete safety or predicate checks"
  let tr := (← engineTrace g model "engine.json").reverse
  let parts : List (String × Json) ← if tr.isEmpty then do
      let .ok ways := waysOf x.context states | throwError "unfair trap"
      let .kept (.past hs) := past x.context.base x.property.reads x.root limit
        | throwError "product incomplete"
      unless positive x all ways hs do throwError "no closed product"
      pure [("ways", ways.toJson Way.toJson), ("product", (Kept.past hs).toJson)]
    else do
      let some l := extendPast x tr | throwError "no fair extension of this failure"
      pure [("trace", toJson (tr.map V.toJson)), ("at", toJson (tr.length - 1)), ("loop", l.toJson)]
  let data := Json.mkObj (("states", toJson (states.map V.toJson)) :: parts)
  IO.FS.writeFile "fair.json" data.compress

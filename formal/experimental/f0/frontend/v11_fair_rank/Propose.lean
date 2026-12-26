import Select

/-!
An untrusted consumer of Spock's F0014 rankings. It runs on the same graph and model
as the proof. The proof imports neither this module nor Select.
-/

namespace F0.V11.Search.FairRank
open Lean (Json toJson)

abbrev Level := Nat × Option Nat
abbrev Node := Nat × List Level

/-- Spock numbers components from sinks up. Outside the domain of a weak goal,
put the nodes first: a path can enter them but has no further obligation there.
Inside a strong helper, the same convention applies where the helper is enabled. -/
partial def arrange (c : FairContext) (nodes : List Node) : Piece := Id.run do
  let mut outside := []
  let mut groups : Std.TreeMap Nat (Option Nat × List Node) := ∅
  for (i, levels) in nodes do
    match levels with
    | [] => outside := i :: outside
    | (r, h) :: rest =>
      let (_, others) := groups.getD r (h, [])
      groups := groups.insert r (h, (i, rest) :: others)
  let low : List Piece := if outside.isEmpty then [] else [(outside, fun _ => .done)]
  return join (low ++ groups.toList.map fun (_, h, group) =>
    match h with
    | none => (group.map Prod.fst, fun _ => .often (enabledMark c))
    | some i =>
      if c.model.fairness.clauses[i]?.any (·.strong) then
        let (order, nested) := arrange c group
        (order, fun n => .strong (2*i) (2*i+1) (nested n))
      else (group.map Prod.fst, fun _ => .often (2*i)))

def ranks (c : FairContext) (f : FairRefined) (vs : List V) (doc : Json) : Except String Json := do
  let goals ← (← (← doc.getObjVal? "certificate").getObjVal? "fairness").getArr?
  unless goals.size == f.goals.fairness.clauses.length do throw "different numbers of goals"
  let pieces ← goals.toList.mapM fun goal => do
    let levels ← goal.getObjValAs? (List (List Level)) "levels"
    unless levels.length == vs.length do throw "missing levels"
    let (order, rule) := arrange c (levels.zipIdx.map Prod.swap)
    return (Std.HashMap.ofList order.zipIdx, (rule 0).toJson)
  let rows := vs.zipIdx.map fun (v, i) => (v, pieces.map (·.1.getD i 0))
  let numbers := treeOf (rows.mergeSort fun a b => (a.1.cmp b.1).isLE)
  return .mkObj [("numbers", numbers.toJson toJson), ("rules", .arr (pieces.map Prod.snd).toArray)]

abbrev Ways := Std.TreeMap V Way V.cmp

/-- Try one deterministic continuation. Follow a changing fairness action until
all are disabled or we reach a known suffix. The kernel checks legality, descent
and fairness of the terminal stutter. A cycle or exhausted budget gives no proof. -/
def drain (model : Fairness) (ways : Ways) (v : V) : Nat → Option (Way × Ways)
  | 0 => none
  | fuel + 1 => do
    if let some way := ways.get? v then return (way, ways)
    for k in model.clauses.reverse do
      let .ok ws := model.changes k v | none
      if let w :: _ := ws then
        let (next, ways) ← drain model ways w fuel
        let way := Way.step (next.left + 1) w
        return (way, ways.insert v way)
    let way := Way.loop ⟨[], v, []⟩
    return (way, ways.insert v way)

def propose (g : Surface.Graph) (m : String) (c : FairContext) : IO Unit := do
  let mut states := []
  let mut proofs := #[]
  for f in c.judged do
    let doc ← fileJson s!"engine-{f.refined.at_.index}.json"
    let vs ← IO.ofExcept (Hint.engineStates g m doc)
    if vs.isEmpty || vs.length > Select.replayable then throw (.userError "outside the finite replay budget")
    if states.isEmpty then states := vs.mergeSort fun a b => (a.cmp b).isLE
    proofs := proofs.push (← IO.ofExcept (ranks c f vs doc))
  let mut ways : Ways := ∅
  for v in states do
    let some (_, extended) := drain c.model.fairness ways v Select.searchable
      | throw (.userError "no continuation found")
    ways := extended
  let tree : Certificate := ⟨m, none, states⟩
  Select.write "cert.json" tree.toJson
  Select.write "evidence.json" (.mkObj [
    ("ways", (treeOf ways.toList).toJson Way.toJson), ("ranks", .arr proofs)])

def run (args : List String) : IO Unit := do
  let [mode, m] := args | throw (.userError "expected plan or propose and a model")
  let g ← graphFile "graph.json"
  let .ok c := readF g m | throw (.userError "no finite refinement reading")
  if c.judged.isEmpty then throw (.userError "no selected fair request")
  match mode with
  | "plan" =>
    let .ok t := readT g m | throw (.userError "no temporal reading")
    let .ok (plan, _) := prepare g m | throw (.userError "no plan")
    let out := FairRefineStatementV11.Outcome.holds [] c.selected
    let pending := FairRefineStatementV11.pendingOf g m out
    let omitted := FairRefineStatementV11.retained plan c.base.standings pending t.standings c.model.vacant out
    Select.write "plan.json" (.mkObj [("requests", toJson (c.judged.map (·.refined.at_.index))),
      ("omitted", toJson omitted)])
  | "propose" => propose g m c
  | _ => throw (.userError "unknown mode")

end F0.V11.Search.FairRank

def main := F0.V11.Search.FairRank.run

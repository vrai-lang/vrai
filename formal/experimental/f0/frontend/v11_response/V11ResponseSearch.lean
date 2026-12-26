import V11ResponseQuote
import V11RecurrenceSearch

/-! Untrusted search over the suffix from a trigger up to a reply.
Keep the existing product budgets, summed over all instances of a
single request. Emptiness is checked locally during replay. -/

namespace F0.V11.Search

private structure Pending where
  ids : Std.TreeMap V Nat V.cmp := ∅
  todo : Array V := #[]
  arcs : Array Arc := #[]

private def Pending.add (g : Pending) (v : V) : Pending :=
  if g.ids.contains v then g else
    { g with ids := g.ids.insert v g.todo.size, todo := g.todo.push v }

/-- The graph may include a state at which the original trigger is false.
A request remains owed until the goal actually holds. -/
private def pending (c : ConfinedContext) (vs : List V) (q : Response.Request) (nodes arcs : Nat) :
    Except String Pending := do
  let mut g : Pending := {}
  for v in vs do
    let .ok p := q.test q.trigger v | throw "undefined trigger"
    let .ok b := q.test q.goal v | throw "undefined goal"
    if p && !b then
      if g.todo.size ≥ nodes then throw "state budget"
      g := g.add v
  let mut i := 0
  while h : i < g.todo.size do
    let v := g.todo[i]
    for w in v :: onward c.context v do
      if said (q.test q.goal w) then continue
      if g.arcs.size ≥ arcs then throw "arc budget"
      if !g.ids.contains w && g.todo.size ≥ nodes then throw "state budget"
      g := g.add w
      let some j := g.ids.get? w | throw "missing state"
      g := { g with arcs := g.arcs.push (Response.marked c.fairness i j v w) }
    i := i + 1
  return g

private def proveResponses (c : ConfinedContext) (vs : List V) (qs : List Response.Request) :
    Except String (List Response.Evidence) := do
  let mut left := Select.searchable
  let mut arcs := Select.arcs
  let mut proofs := []
  for q in qs do
    let g ← pending c vs q left arcs
    left := left - g.todo.size
    arcs := arcs - g.arcs.size
    let cs := fairConds 0 c.fairness.clauses
    let (fair, order, proof) := solve cs (List.range g.todo.size) g.arcs.toList
    unless fair.isEmpty do throw "fair pending cycle"
    let mut number : Std.TreeMap V Nat V.cmp := ∅
    for (id, rank) in order.zipIdx do
      let some v := g.todo[id]? | throw "unknown node"
      number := number.insert v rank
    proofs := (Response.Evidence.mk (treeOf number.toList) (proof 0)) :: proofs
  return proofs.reverse

def proposeResponses (path m : String) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g m | IO.println "open: context"; return
  unless c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty do
    IO.println "open: other obligations"
    return
  let rules := c.standings.filterMap fun (k, _) => (Response.read g m c k).map (k, ·)
  if rules.isEmpty then
    IO.println "open: property"
    return
  let .closed vs := exploreR c.refined Select.replayable | IO.println "open: closure"; return
  IO.println s!"states {vs.length}"
  let mut candidates := []
  for (k, qs) in rules do
    match proveResponses c vs qs with
    | .error e => IO.println s!"open: {e}"
    | .ok xs =>
      let key := occurrenceKey k
      IO.FS.writeFile s!"responses-{key}.json" (Lean.Json.arr (xs.map Response.Evidence.toJson).toArray).compress
      candidates := key :: candidates
  if candidates.isEmpty then return
  let some ways := routes c vs | IO.println "open: continuation"; return
  IO.FS.writeFile "cert.json" (Certificate.mk m none vs).toJson.compress
  IO.FS.writeFile "ways.json" (ways.toJson Way.toJson).compress
  for key in candidates.reverse do IO.println s!"candidate {key}"

end F0.V11.Search

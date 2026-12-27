import Select
import RecurrenceEvidence

/-! Untrusted proposals. Only the safety closure needs the full state set.
Search for fair loops in a bounded subgraph, then assign distances to
those loops over the admitted edges. A missing witness leaves us open. -/

namespace F0.V11.Search
open Recurrence

private abbrev Edges := Std.TreeMap V (List V) V.cmp

/-- A prefix of a breadth-first walk. Count stutters against the arc budget.
Omitting an edge can lose a witness but cannot certify a spurious one:
marks still use raw enabling, and the kernel checks every loop again. -/
private def sample (edges : Edges) (starts : List V) : Edges := Id.run do
  let mut graph : Edges := ∅
  let mut todo := starts.toArray
  let mut i := 0
  let mut left := Select.arcs
  while h : i < todo.size do
    if graph.size ≥ Select.searchable || left == 0 then break
    let v := todo[i]
    i := i + 1
    if graph.contains v then continue
    let ws := (edges.getD v []).take (left - 1)
    left := left - 1 - ws.length
    graph := graph.insert v ws
    todo := todo ++ ws.toArray
  return graph

private def loopsIn (c : ConfinedContext) (edges : Edges) : List (Loop V) :=
  let g := sample edges (c.base.starts.filter (admitted c.context none))
  let x : Product := ⟨c.strict, fun _ _ => false, []⟩
  let n := unfoldBy (fun v => (g.getD v []).filter g.contains) x (g.keys.map (·, []))
  let (fair, _) := solve x.conds (List.range n.nodes.size) n.arcs
  fair.filterMap fun arcs => do
    let l ← lassoIn x.conds { n with arcs } (arcs.map (·.src)) arcs
    pure (shorten c.fairly l)

/-- Witness fair continuation over the admitted part of a closed safety table. -/
def routes (c : ConfinedContext) (states : List V) : Option (Map Way) := do
  let edges : Edges := states.foldl (fun acc v => acc.insert v (onward c.context v)) ∅
  let back := edges.toList.foldl (fun (acc : Edges) (v, ws) =>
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
      for l in loopsIn c edges do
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

def proposeRecurrence (path m : String) (limit : Nat := Select.replayable) (driver : Bool := false) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g m | IO.println "open: context"; return
  unless c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty do
    IO.println "open: other obligations"
    return
  let rules := c.standings.filterMap fun (k, _) => do
    let r ← readRule g m c k
    if driver then
      -- Only the ordinary route can explain an omitted test expectation.
      let (left, _, _) ← RecurrenceStatementV11.describe g m k
      guard (!left.any fun setting => setting.1 == "expect")
    return (k, r)
  if rules.isEmpty then
    IO.println "open: property"
    return
  let .closed vs := exploreR c.refined (min limit Select.replayable) | IO.println "open: closure"; return
  IO.println s!"states {vs.length}"
  let accepted := rules.filter fun (_, r) => vs.all (Recurrence.row c r)
  if accepted.isEmpty then
    IO.println "open: local condition"
    return
  let some ways := routes c vs | IO.println "open: continuation"; return
  IO.FS.writeFile "cert.json" (Certificate.mk m none vs).toJson.compress
  IO.FS.writeFile "ways.json" (ways.toJson Way.toJson).compress
  for (k, r) in accepted do
    if driver then
      let status := if (Recurrence.readWith true g m c k).isSome && RecurrenceStatementV11.witness c then
          "witnessed"
        else if vs.all (RecurrenceStatementV11.excludes c r) then "impossible"
        else "unknown"
      IO.println s!"conditional {occurrenceKey k} {status}"
    else IO.println s!"candidate {occurrenceKey k}"

end F0.V11.Search

def main (args : List String) : IO Unit := do
  let [path, m] := args | throw (.userError "expected a source graph and model")
  F0.V11.Search.proposeRecurrence path m

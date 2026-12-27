import Select
import RecurrenceEvidence

/-! Untrusted proposals. Only the safety closure needs the full state set.
Search for fair loops in a bounded subgraph, then assign distances to
those loops over the admitted edges. A missing witness leaves us open. -/

namespace F0.V11.Search
open Recurrence

def routes := routesQ Select.searchable Select.arcs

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

import V11ResponseSearch
import V11Direct

namespace F0.V11.Search

private def chooseHelpers (c : ConfinedContext) (vs : List V)
    (qs : List Response.Request) : Option (List Nat) :=
  qs.mapM fun q => (List.range c.fairness.clauses.length).find? fun i =>
    vs.all (Response.Direct.supported c.fairness q i)

def proposeDirect (path m : String) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g m | IO.println "open: context"; return
  unless c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty do
    IO.println "open: other obligations"
    return
  let rules := c.standings.filterMap fun (k, _) => (Response.read g m c k).map (k, ·)
  if rules.isEmpty then
    IO.println "open: property"
    return
  let .closed vs := explore c.context Select.replayable | IO.println "open: closure"; return
  IO.println s!"states {vs.length}"
  let mut candidates := []
  for (k, qs) in rules do
    let some indexes := chooseHelpers c vs qs | continue
    let key := occurrenceKey k
    IO.FS.writeFile s!"helpers-{key}.json" (Lean.toJson indexes).compress
    candidates := key :: candidates
  if candidates.isEmpty then
    IO.println "open: no fixed clause"
    return
  let some ways := routes c vs | IO.println "open: continuation"; return
  IO.FS.writeFile "cert.json" (Certificate.mk m none vs).toJson.compress
  IO.FS.writeFile "ways.json" (ways.toJson Way.toJson).compress
  for key in candidates.reverse do IO.println s!"candidate {key}"

end F0.V11.Search

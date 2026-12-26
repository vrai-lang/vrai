import Select
import V11LocalProgress

namespace F0.V11.Search

def proposeLocal (path m : String) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g m | IO.println "open: context"; return
  unless c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty do
    IO.println "open: other obligations"
    return
  if c.judged.isEmpty || c.judged.length != c.standings.length then
    IO.println "open: property"
    return
  let .closed vs := exploreR c.refined Select.replayable | IO.println "open: closure"; return
  IO.println s!"states {vs.length}"
  unless vs.all (LocalProgress.row c) do
    IO.println "open: local condition"
    return
  IO.FS.writeFile "cert.json" (Certificate.mk m none vs).toJson.compress
  for j in c.judged do IO.println s!"candidate {occurrenceKey j.at_}"

end F0.V11.Search

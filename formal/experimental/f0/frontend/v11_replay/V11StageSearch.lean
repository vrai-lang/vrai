import V11DirectSearch
import V11StabilizationSearch

namespace F0.V11.Search

/-- Keep the two existing writers and their files. Mark the kind in the
untrusted proposal so the driver can ask for the corresponding theorem. -/
private def candidates (kind : String) (write : IO Unit) : IO Unit := do
  let (out, _) ← IO.FS.withIsolatedStreams write (isolateStderr := false)
  for line in out.trimAscii.toString.splitOn "\n" do
    match line.splitOn " " with
    | ["candidate", key] => IO.println s!"candidate {kind}.{key}"
    | _ => IO.println line

def proposeStaged (path model : String) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g model | IO.println "open: context"; return
  let reply := c.standings.any fun (k, _) => (Response.read g model c k).isSome
  let steady := c.standings.any fun (k, _) => (Stabilization.read g model c k).isSome
  if reply then candidates "response" (proposeDirect path model)
  if steady then candidates "stability" (proposeStability path model)
  unless reply || steady do IO.println "open: property"

end F0.V11.Search

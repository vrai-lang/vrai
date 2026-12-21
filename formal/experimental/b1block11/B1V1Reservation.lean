import B1V1Inventory

/- Private test for the pre-search decision. The parent retains the decoded
   graph and invocation. The only classifier and limits are the imported
   V1.classify and its within test. Nothing here assigns a provider. -/
namespace B1.V1.Scheduled.Sample
open Lean (Json toJson)
open F0029.RustSearch

-- Test serialization of retained values. Preserve option order and duplicates.
private def sourceInput (graph : Json) (c : Scope.Invocation) : Json :=
  Json.mkObj [("graph",graph),("model",toJson c.model),("options",toJson c.options)]

private def preflight (bytes : String) : Except String Json := do
  let input ← Json.parse bytes
  let graph ← input.getObjVal? "graph"
  let c : Scope.Invocation := ⟨← input.getObjValAs? String "model",
    ← input.getObjValAs? (List (String × String)) "options"⟩
  unless bytes == (sourceInput graph c).compress && strict c.model c.options do
    throw "unexpected classifier input"
  let g ← Surface.decodeGraph graph
  let some q := classify g c | throw "B1 refusal"
  let l := q.reading.layout
  -- Project only source facts for the matrix. Request.json uses entry and model.
  let ref : CertifiedRun.Identity := ⟨g.entry,c.model,"","","","","",""⟩
  return Json.mkObj [("requests",toJson ((requested l).map (Request.json ref))),
    ("bounds",toJson (l.binding.generated.map (·.name))),("delta",toJson l.delta),
    ("slots",toJson (l.sites.map (·.physical))),("enabled",toJson l.binding.deadlock.enabled)]

-- Fixture IO only. Load the exported value once, before the pure preflight.
private def projectSource (dir model : String) : IO Unit := do
  let root := s!"captures/{dir}"
  let graph ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{root}/graph.json"))
  let c : Scope.Invocation :=
    ⟨model,[("experimental-certified-run",""),("experimental-require-certification",""),
        ("model",model),("root",".")]⟩
  let input := sourceInput graph c
  let bytes := input.compress
  let hint ← IO.ofExcept (preflight bytes)
  let slots ← IO.ofExcept (hint.getObjValAs? (List Nat) "slots")
  IO.FS.writeFile s!"{root}/layout.json" (Json.mkObj [("source",input),("hint",hint)]).compress
  IO.println s!"{dir} source-only preflight slots={slots}"

#eval do
  projectSource "orbit" "orbit"
  projectSource "die_hard" "die_hard"
  projectSource "front" "probe"
  projectSource "stuck" "probe"

end B1.V1.Scheduled.Sample

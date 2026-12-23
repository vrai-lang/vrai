import B1V1Inventory
import RustSearchInputs

/- Private pre-search adapter. No program, outcome, claimed issuer or packet
   identity participates. The provider independently recomputes its layout. -/
namespace Block12
open Lean (Json toJson)

def select (raw : Json) : Except String Json := do
  let graph ← raw.getObjVal? "graph"
  let c : Scope.Invocation := ⟨← raw.getObjValAs? String "model",
    ← raw.getObjValAs? (List (String × String)) "options"⟩
  unless raw == Json.mkObj [("graph",graph),("model",toJson c.model),("options",toJson c.options)]
      && F0029.RustSearch.strict c.model c.options do throw "unexpected source input"
  let g ← Surface.decodeGraph graph
  match B1.V1.classify g c with
  | some q =>
    let l := q.reading.layout
    unless decide (l.binding.mode = .engineLinked) && l.binding.deadlock.enabled do
      throw "wrong B1 mode"
    return Json.mkObj [("eligibility",.str "b1"),("enabled",.bool true),("delta",toJson l.delta)]
  | none =>
    -- Observation only, including the executed-IR #608 control. This branch
    -- cannot select a provider even when the ordinary inventory is in scope.
    let some b := Scope.admitted F0029.RustSearch.limits g c | throw "no inventory"
    unless decide (b.mode = .engineLinked) do throw "wrong observation mode"
    return Json.mkObj [("eligibility",.str "withhold"),("enabled",toJson b.deadlock.enabled)]

run_cmd do
  let input ← IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json"))
  let answer ← IO.ofExcept (select input)
  IO.FS.writeFile "proposal.json" answer.compress

end Block12

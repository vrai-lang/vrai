import B0V1Route
import RustSearchInputs

namespace Pillar
open Lean (Json toJson)
open F0029.RustSearch

/-- Source only. The installed classifiers own their limits. No IR, packet,
    outcome or proposed contract participates in this decision. -/
def preflight (raw : Json) : Except String Json := do
  let input ← raw.getObjVal? "graph"
  let model ← raw.getObjValAs? String "model"
  let options ← raw.getObjValAs? (List (String × String)) "options"
  unless raw == Json.mkObj [("graph",input),("model",.str model),("options",toJson options)]
      && strict model options do throw "unexpected preflight input"
  let graph ← Surface.decodeGraph input
  let eligible ← F0029.B0.V1.route graph model
  let some b := Scope.admitted limits graph ⟨model,options⟩ | throw "scope admission"
  unless decide (b.mode = .engineLinked) do throw "proof-only invocation"
  let answer := match eligible with
    | .source => "structural"
    | .recording => "grammar_exclusion"
  return Json.mkObj [("eligibility",.str answer),("enabled",toJson b.deadlock.enabled)]

end Pillar

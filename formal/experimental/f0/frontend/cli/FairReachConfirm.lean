import FairReachReview
import Release

/-! Re-read the job and check the compiled result before reporting its occurrence.
This proof is separate from the projected receipt. -/
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536

example : FairReach.Claim (inputGraph% "graph.json") modelName% fairPlace fairAnswer := fairResult

run_cmd do
  Release.audit ``fairResult [``FairReach.readQuestion, ``FairReach.accepts,
    ``FairReach.proved, ``BranchInduct.covers] []
  let answer := if fairAnswer then "holds" else "refuted"
  let key := s!"{fairPlace.position}.{fairPlace.index}"
  IO.FS.writeFile "checked.json" (Lean.Json.mkObj [(key, .str answer)]).compress

import FairReachSearch
import CanonicalQuote
import FairReachStatementV11

/-! Replay one root fair existential. Only the source graph and model
come from the job. A failed search has no negative meaning. -/
open Lean Elab Command F0.V11 FairReach
set_option Elab.async false
set_option maxRecDepth 65536

elab "fairDetails% " model:str : term => do
  let g ← graphFile "graph.json"
  let some q := readQuestion g model.getString | throwError "no question"
  let some d := FairReachStatementV11.describe g model.getString q.place | throwError "no scope"
  return toExpr d

run_cmd do
  let model ← IO.FS.readFile "model"
  let some q := readQuestion (← graphFile "graph.json") model
    | return ← IO.FS.writeFile "open" "unsupported property or context"
  let some _ := FairReachStatementV11.describe (← graphFile "graph.json") model q.place
    | return ← IO.FS.writeFile "open" "unsupported remaining duties"
  let some evidence := Search.FairReach.propose q
    | return ← IO.FS.writeFile "open" "no fair path or obstruction proved"
  let m := Syntax.mkStrLit model
  let pos := Syntax.mkNumLit (toString q.place.position)
  let idx := Syntax.mkNumLit (toString q.place.index)
  let answer ← if evidence.negative then `(false) else `(true)
  let place := mkIdent `fairPlace
  let info := mkIdent `fairDetails
  elabCommand (← `(def $info : FairReachStatementV11.Details := fairDetails% $m:str))
  let holds := mkIdent `fairAnswer
  elabCommand (← `(def $place : Occurrence := ⟨$pos, $idx⟩))
  elabCommand (← `(def $holds : Bool := $answer))
  elabCommand (← `(theorem $(mkIdent `fairResult) :
      FairReachStatementV11.Claim (inputGraph% "graph.json") $m $place $info $holds :=
    ⟨kernel_rfl%,
    FairReach.proved (q := question% "graph.json" $m:str) (e := proposal% "graph.json" $m:str)
      kernel_rfl% kernel_rfl%⟩))

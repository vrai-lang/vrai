import FairReachSearch
import CanonicalQuote

/-! A separate proof for one omitted property. Only the source graph and model
come from the job. A failed search has no negative meaning. -/
open Lean Elab Command F0.V11 FairReach
set_option Elab.async false
set_option maxRecDepth 65536

run_cmd do
  let model ← IO.FS.readFile "model"
  let some q := readQuestion (← graphFile "graph.json") model
    | return ← IO.FS.writeFile "open" "unsupported property or context"
  let some evidence := Search.FairReach.propose q
    | return ← IO.FS.writeFile "open" "no fair path or obstruction proved"
  let m := Syntax.mkStrLit model
  let pos := Syntax.mkNumLit (toString q.place.position)
  let idx := Syntax.mkNumLit (toString q.place.index)
  let answer ← if evidence.negative then `(false) else `(true)
  let place := mkIdent `fairPlace
  let holds := mkIdent `fairAnswer
  elabCommand (← `(def $place : Occurrence := ⟨$pos, $idx⟩))
  elabCommand (← `(def $holds : Bool := $answer))
  elabCommand (← `(theorem $(mkIdent `fairResult) :
      FairReach.Claim (inputGraph% "graph.json") $m $place $holds :=
    FairReach.proved (q := question% "graph.json" $m:str) (e := proposal% "graph.json" $m:str)
      kernel_rfl% kernel_rfl%))

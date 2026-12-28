import FairReachReview
import Release

/-! Restate the compiled theorem against the current job before issuing a receipt. -/
open F0.V11 Lean
set_option Elab.async false
set_option maxRecDepth 65536

example : FairReachStatementV11.Claim (inputGraph% "graph.json") modelName% fairPlace fairDetails fairAnswer :=
  fairResult

run_cmd do
  Release.audit ``fairResult (Release.roots .fairReach) []
  let (bound, strong, settings) := fairDetails
  let omitted := settings.filter (·.1 == "expect")
  let at_ := Json.mkObj [("position", fairPlace.position), ("index", fairPlace.index)]
  let horizon := match bound with
    | none => Json.str "unbounded"
    | some n => Json.mkObj [("within", toJson n)]
  let proof := Json.mkObj [("property", at_), ("bound", horizon), ("strong", toJson strong),
    ("settings", toJson settings), ("holds", toJson fairAnswer)]
  let receipt := Json.mkObj [("statement", Report.Statement.fairReach.name),
    ("request", ← IO.FS.readFile "request"), ("fair_reach", proof)]
  let status := if !fairAnswer then "refuted" else if omitted.isEmpty then "verified-full" else "verified-projected"
  let scope := if status == "verified-full" then [] else [("scope", toJson (Report.Scope.mk omitted [] []))]
  -- The obstruction applies to all possible hits from the first start.
  let failure := if fairAnswer then [] else
    [("failure", Json.mkObj [("propertyFalse", at_)]), ("states", toJson 1)]
  let fields : List (String × Json) := [("status", status), ("engine", "induction"), ("semantics", "v1.1"),
    ("fair_reach", proof), ("receipt", receipt)]
  let result := Json.mkObj (fields ++ scope ++ failure)
  IO.FS.writeFile "audited.json" result.compress

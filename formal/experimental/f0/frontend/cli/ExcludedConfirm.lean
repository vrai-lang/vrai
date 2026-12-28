import ExcludedReview
import Release

open Lean F0.V11
set_option Elab.async false
set_option maxRecDepth 65536

example : ExcludedStatementV11.Claim (inputGraph% "graph.json") modelName% excludedSlots
    excludedIndex excludedTrace := excludedResult

run_cmd do
  Release.stated ``excludedResult .excluded
  Release.audit ``excludedResult (Release.roots .excluded) []
  let g ← graphFile "graph.json"
  let .ok (env, ty) := stateType g (← IO.FS.readFile "model") | throwError "state type"
  let .ok states := excludedTrace.reverse.mapM (encodeValue env ty) | throwError "state encoding"
  let proof := Json.mkObj [("constraints", toJson excludedSlots), ("invariant", toJson excludedIndex),
    ("trace", toJson states)]
  let receipt := Json.mkObj [("statement", Report.Statement.excluded.name),
    ("request", ← IO.FS.readFile "request"), ("excluded_successor", proof)]
  let failure := Json.mkObj [("excludedInvariant", Json.mkObj [("index", toJson excludedIndex)])]
  let result := Json.mkObj [("status", "refuted-at-excluded-successor"), ("engine", "finite"),
    ("semantics", "v1.1"), ("scope", toJson (Report.Scope.mk [] excludedSlots [])),
    ("states", toJson states.length), ("failure", failure), ("excluded_successor", proof), ("receipt", receipt)]
  IO.FS.writeFile "audited.json" result.compress

import V11ResponseCert
import V11RecurrenceQuote

namespace F0.V11.Response
open Lean Elab Term

deriving instance ToExpr for Request
deriving instance ToExpr for Evidence

def Evidence.toJson (a : Evidence) : Json := .mkObj [
  ("number", a.number.toJson Lean.toJson), ("dead", a.dead.toJson)]

def Evidence.ofJson (j : Json) : Except String Evidence := do
  pure ⟨← Map.ofJson fromJson? (← j.getObjVal? "number"), ← Empty.ofJson (← j.getObjVal? "dead")⟩

/-- Literal evidence paired in source order. The theorem checks the entire
list of requests against the graph, including multiplicity and order. -/
elab "responses% " path:str model:str pos:num idx:num proof:str : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some qs := Response.read g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported property"
  let .arr entries ← fileJson proof.getString | throwError "expected a list of response proofs"
  match entries.toList.mapM Evidence.ofJson with
  | .ok xs =>
    unless xs.length == qs.length do throwError "missing or extra response proofs"
    return toExpr (qs.zip xs)
  | .error e => throwError "responses: {e}"

end F0.V11.Response

import V11BehaviorCert
import V11FairRefineQuote

/-!
# Quoting contexts with one fairness for properties and requests

As in `V11FairRefineQuote`, this only writes literals, and the kernel checks each context against `readB`. The
certificates use `behaviorProof%` and `lasso%` for a property, `fairProof%` and `fairLasso%`
for a request.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Products
deriving instance ToExpr for Reading
deriving instance ToExpr for Goal
deriving instance ToExpr for BehaviorContext
deriving instance ToExpr for BehaviorProof

def BehaviorProof.ofJson (j : Json) : Except String BehaviorProof := do
  if let .arr items := j then
    return .products (.parts (← items.toList.mapM Proof.ofJson))
  let .ok parts := j.getObjVal? "suffixes" | return .products (.whole (← Proof.ofJson j))
  let ways ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
  let ps ← (← parts.getArr?).toList.mapM fun e => do
    let nodes ← Map.ofJson fromJson? (← e.getObjVal? "nodes")
    pure (nodes, ← Empty.ofJson (← e.getObjVal? "empty"))
  return .suffixes ways ps

elab "behaviorProof% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "proof" BehaviorProof.ofJson)

def behaviorContextFile (path model : String) : TermElabM BehaviorContext := do
  let _ ← refineContextFile path model .finite
  match readB (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "behavior: {e}"
  | .error _ => throwError "behavior: no meaning"

/-- What `readB` gives for a model of an exported graph. -/
elab "behavior% " path:str model:str : term => do
  return toExpr (← behaviorContextFile path.getString model.getString)

end F0.V11

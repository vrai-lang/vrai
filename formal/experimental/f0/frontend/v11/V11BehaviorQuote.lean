import V11BehaviorCert
import V11FairRefineQuote

/-!
# Quoting contexts with one fairness for properties and requests

As in `V11FairRefineQuote`, this only writes literals, and the kernel checks each context against `readB`. The
certificates are those of the two older files: `proof%` and `lasso%` for a property, `fairProof%` and `fairLasso%`
for a request.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for BehaviorProof

/-- Keep the single product encoding for existing certificates. -/
elab "products% " path:str key:str : term => do
  let ps ← entry path.getString key.getString "proof" fun
    | .arr items => BehaviorProof.parts <$> items.toList.mapM Proof.ofJson
    | j => BehaviorProof.whole <$> Proof.ofJson j
  return toExpr ps

deriving instance ToExpr for Reading
deriving instance ToExpr for Goal
deriving instance ToExpr for BehaviorContext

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

import V11Cert
import V11StepCert

/-!
# Quoting models with step properties

As in `V11Quote`, this only writes literals, and the kernel checks each against `readS`.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for StepFailure
deriving instance ToExpr for Listing
deriving instance ToExpr for StepProperty
deriving instance ToExpr for StepContext

def stepContextFile (path model : String) : TermElabM StepContext := do
  let _ ← contextFile path model
  match readS (← graphFile path) model with
  | .ok s => pure s
  | .error (.admission e) => throwError "step properties: {e}"
  | .error _ => throwError "step properties: no meaning"

/-- What `readS` gives for a model of an exported graph. -/
elab "steps% " path:str model:str : term => do
  return toExpr (← stepContextFile path.getString model.getString)

end F0.V11

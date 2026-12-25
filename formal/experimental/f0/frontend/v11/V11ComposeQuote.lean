import V11ComposeCert
import V11HandleQuote
import V11SpecializeQuote
import V11RefineQuote

/-!
# Quoting composed models

This only writes literals. The kernel checks each one against `compose` and `readR`, so an error here can fail a
proof and cannot make a false one.
-/

namespace F0.V11.Compose
open Lean Elab Term

deriving instance ToExpr for Normal

def composedFile (path model : String) : TermElabM Normal := do
  match compose (← graphFile path) model with
  | .ok n => pure n
  | .error e => throwError "composition: {e}"

/-- The normal form of a model of an exported graph, with what each pass gave. -/
elab "composed% " path:str model:str : term => do
  return toExpr (← composedFile path.getString model.getString)

/-- What `readR` gives for the normal form, by the finite route. -/
elab "composedContext% " path:str model:str : term => do
  match readR (← composedFile path.getString model.getString).graph model.getString .finite with
  | .ok c => return toExpr c
  | .error (.admission e) => throwError "admission: {e}"
  | .error _ => throwError "the normal form has no meaning"

end F0.V11.Compose

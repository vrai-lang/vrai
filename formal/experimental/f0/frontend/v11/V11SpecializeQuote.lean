import V11SpecializeCert
import V11Cert
import SemQuote

/-!
# Quoting models with generic functions and closures

This only writes literals. The kernel checks each one against `specialize` and `readC`, so an error here can fail a
proof and cannot make a false one.
-/

namespace F0.V11.Specialize
open Lean Elab Term

deriving instance ToExpr for Instance
deriving instance ToExpr for Normal

def normalFile (path model : String) : TermElabM Normal := do
  match specialize (← graphFile path) model with
  | .ok n => pure n
  | .error e => throwError "generics: {e}"

/-- The first-order form of a model of an exported graph. -/
elab "firstOrder% " path:str model:str : term => do
  return toExpr (← normalFile path.getString model.getString)

def readNormal (path model : String) : TermElabM Context := do
  match readC (← normalFile path model).graph model with
  | .ok c => pure c
  | .error (.admission e) => throwError "admission: {e}"
  | .error _ => throwError "the first-order form has no meaning"

/-- What `readC` gives for the first-order form: the program, and the constraints. -/
elab "specialized% " path:str model:str : term => do
  return toExpr (← readNormal path.getString model.getString).base

elab "specializedLimits% " path:str model:str : term => do
  return toExpr (← readNormal path.getString model.getString).constraints

end F0.V11.Specialize

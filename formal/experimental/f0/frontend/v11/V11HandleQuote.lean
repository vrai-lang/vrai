import V11HandleCert
import V11Cert
import SemQuote

/-!
# Quoting models with handlers

This only writes literals. The kernel checks each one against `normalize` and `readC`, so an error here can
fail a proof and cannot make a false one.
-/

namespace F0.V11.Handle
open Lean Elab Term

deriving instance ToExpr for Op
deriving instance ToExpr for Effect
deriving instance ToExpr for Binding
deriving instance ToExpr for Normal

def normalFile (path model : String) : TermElabM Normal := do
  match normalize (← graphFile path) model with
  | .ok n => pure n
  | .error e => throwError "handlers: {e}"

/-- The normal form of a model of an exported graph. -/
elab "normal% " path:str model:str : term => do
  return toExpr (← normalFile path.getString model.getString)

def readNormal (path model : String) : TermElabM Context := do
  match readC (← normalFile path model).graph model with
  | .ok c => pure c
  | .error (.admission e) => throwError "admission: {e}"
  | .error _ => throwError "the normal form has no meaning"

/-- What `readC` gives for the normal form: the program, and the constraints. -/
elab "handled% " path:str model:str : term => do
  return toExpr (← readNormal path.getString model.getString).base

elab "handledLimits% " path:str model:str : term => do
  return toExpr (← readNormal path.getString model.getString).constraints

end F0.V11.Handle

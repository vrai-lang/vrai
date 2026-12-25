import V11LinkImports
import V11ComposeQuote

/-!
# Quoting sources with imports

This only writes literals. The kernel checks each one against `Import.flatten`, `compose` and `readR`, so an error
here can fail a proof and cannot make a false one.
-/

namespace F0.V11.Import
open Lean Elab Term

deriving instance ToExpr for Place
deriving instance ToExpr for Origin
deriving instance ToExpr for Copy
deriving instance ToExpr for Flat

def flatFile (path model : String) : TermElabM Flat := do
  match flatten (← graphFile path) model with
  | .ok n => pure n
  | .error e => throwError "imports: {e}"

def flatNormal (path model : String) : TermElabM Compose.Normal := do
  match Compose.compose (← flatFile path model).graph model with
  | .ok n => pure n
  | .error e => throwError "composition: {e}"

/-- The one file for a model of an exported graph, with the place of everything in it. -/
elab "flat% " path:str model:str : term => do
  return toExpr (← flatFile path.getString model.getString)

/-- The normal form of that file. -/
elab "flatComposed% " path:str model:str : term => do
  return toExpr (← flatNormal path.getString model.getString)

/-- What `readR` gives for the normal form, by the finite route. -/
elab "flatContext% " path:str model:str : term => do
  match readR (← flatNormal path.getString model.getString).graph model.getString .finite with
  | .ok c => return toExpr c
  | .error (.admission e) => throwError "admission: {e}"
  | .error _ => throwError "the normal form has no meaning"

end F0.V11.Import

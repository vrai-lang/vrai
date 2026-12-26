import V11ProbCert
import V11BranchQuote

/-!
# Quoting properties about chances and their certificates

As in `V11BranchQuote`, this only writes literals. The kernel checks each context against `readQ`, and each certificate by the
functions of `V11ProbCert`. A certificate file has the two lists of numbers for each property that is judged here, and for one
that fails also the start where it does.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Question
deriving instance ToExpr for JudgedQ
deriving instance ToExpr for ProbContext
deriving instance ToExpr for Odds

/-- What `readQ` gives for a model of an exported graph. -/
elab "questioned% " path:str model:str : term => do
  let _ ← temporalContextFile path.getString model.getString
  match readQ (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error _ => throwError "properties: no meaning"

/-! ## The file -/

def Odds.toJson (x : Odds) : Json :=
  let numbers (r : Map Nat) := r.toJson fun (n : Nat) => Lean.toJson n
  .mkObj [("draws", numbers x.draws), ("leads", numbers x.leads)]

def Odds.ofJson (j : Json) : Except String Odds := do
  pure ⟨← Map.ofJson fromJson? (← j.getObjVal? "draws"), ← Map.ofJson fromJson? (← j.getObjVal? "leads")⟩

elab "odds% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "odds" Odds.ofJson)

elab "start% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "start" V.ofJson)

end F0.V11

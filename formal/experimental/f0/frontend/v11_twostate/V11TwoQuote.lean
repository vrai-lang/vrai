import V11TwoFamily
import V11TwoCert
import V11TemporalQuote

/-!
# Quoting properties with binders and predicates of a step

As in `V11TemporalQuote`, whose certificate file this lane shares. This only writes literals, and the kernel checks each
context against `readTwo` or `readFamilyTwo`.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for AtomTwo
deriving instance ToExpr for JudgedTwo
deriving instance ToExpr for TwoContext

/-- The proofs of the conjuncts of a property, in their order. -/
elab "proofs% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "proofs" fun j => do
    let .arr parts := j | throw "proofs"
    parts.toList.mapM Proof.ofJson)

/-- What `readTwo` gives for a model of an exported graph. -/
elab "two% " path:str model:str : term => do
  let _ ← temporalContextFile path.getString model.getString
  match readTwo (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error _ => throwError "properties: no meaning"

elab "familyTwo% " path:str model:str : term => do
  match readFamilyTwo (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error _ => throwError "properties under family fairness: no meaning"

end F0.V11

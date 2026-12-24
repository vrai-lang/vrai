import V11RefineQuote
import V11Assume

/-!
# Quoting models without states

As in `V11Quote`, this only writes literals, and the kernel checks each against `readA`.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Assumption
deriving instance ToExpr for AssumeContext

def assumeContextFile (path model : String) : TermElabM AssumeContext := do
  match readA (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "assumptions: {e}"
  | .error (.gap (.construct r s)) => throwError "assumptions: {r} at {s.lo}"
  | .error (.gap (.frame w)) => throwError "assumptions: {w}"
  | .error (.gap (.name x)) => throwError "assumptions: unknown name {x}"
  | .error _ => throwError "assumptions: no meaning"

/-- What `readA` gives for a model of an exported graph. -/
elab "assume% " path:str model:str : term => do
  return toExpr (← assumeContextFile path.getString model.getString)

/-! ## Quantifiers of an assumption

A proof in pieces needs the parts of a quantifier as literals. `i` is the place of the assumption. `picks` goes into
nested quantifiers, by the place of a value in the domain of each. -/

structure Quantifier where
  fuel : Nat
  env : List V
  dom : Core
  body : Core
  values : List V

/-- The quantifier under `picks`, with the fuel at which its domain and its body are evaluated. -/
def quantifierAt (c : AssumeContext) (i : Nat) (picks : List Nat) : Except String Quantifier := do
  let some a := c.assumptions[i]? | throw "no such assumption"
  let some b := nth c.prog.funcs a.pred | throw "no such function"
  go (budget - 1) [] b picks
where
  go : Nat → List V → Core → List Nat → Except String Quantifier
    | n + 1, env, .all d b, ks | n + 1, env, .exists_ d b, ks => do
      let .ok (.list vs) := eval c.prog n env d | throw "domain"
      match ks with
      | [] => return ⟨n, env, d, b, vs⟩
      | k :: ks => do
        let some v := vs[k]? | throw "no such value"
        go n (v :: env) b ks
    | _, _, _, _ => throw "no quantifier"

def quantifierFile (path model : String) (i : Nat) (picks : List Nat) : TermElabM Quantifier := do
  match quantifierAt (← assumeContextFile path model) i picks with
  | .ok q => pure q
  | .error e => throwError "assumption {i}: {e}"

private def numbers (xs : Syntax.TSepArray `num ",") : List Nat := xs.getElems.toList.map (·.getNat)

elab "domain% " path:str model:str i:num "[" picks:num,* "]" : term => do
  return toExpr (← quantifierFile path.getString model.getString i.getNat (numbers picks)).dom

elab "body% " path:str model:str i:num "[" picks:num,* "]" : term => do
  return toExpr (← quantifierFile path.getString model.getString i.getNat (numbers picks)).body

/-- `count` values of the domain from place `start` on, in the order of the evaluator. -/
elab "values% " path:str model:str i:num "[" picks:num,* "]" start:num count:num : term => do
  let q ← quantifierFile path.getString model.getString i.getNat (numbers picks)
  return toExpr ((q.values.drop start.getNat).take count.getNat)

/-- The function at place `i` of the list, in the table. -/
elab "pred% " path:str model:str i:num : term => do
  let c ← assumeContextFile path.getString model.getString
  let some a := c.assumptions[i.getNat]? | throwError "no such assumption"
  return toExpr a.pred

end F0.V11

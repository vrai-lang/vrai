import V11RefineQuote
import V11AssumeRules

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

/-! ## Comprehensions of a function

A proof by `sift` needs the filter and the columns as literals. `f` is a place in the table of functions, and
`picks` are places of the entries that are filled in, one for each key from the first on. -/

/-- The first comprehension in `e` that no binder is around, with its fuel. -/
def collectIn : Nat → Core → Option (Nat × Core × Core)
  | n, .collect d b => some (n, d, b)
  | n + 1, .op _ es => es.findSome? (collectIn n)
  | _, _ => none

def collectFile (path model : String) (f fuel : Nat) : TermElabM (AssumeContext × Nat × Core × Core) := do
  let c ← assumeContextFile path model
  let some b := nth c.prog.funcs f | throwError "no such function"
  let some (n + 1, d, b) := collectIn fuel b | throwError "no comprehension in function {f}"
  return (c, n, d, b)

/-- The columns of the comprehension over tables in a function. -/
def columnsFile (path model : String) (f : Nat) : TermElabM (List (List V)) := do
  let (c, n, d, _) ← collectFile path model f budget
  let .op .maps [ks, vs] := d | throwError "no tables in function {f}"
  match evalU c.prog n [] ks, evalU c.prog n [] vs with
  | .ok (.list ks), .ok (.list vs) => return columnsOf ks vs
  | _, _ => throwError "keys and values of function {f}"

/-- The body of the comprehension in a function, which gives a list for each element of the domain. -/
elab "keep% " path:str model:str f:num : term => do
  let (_, _, _, b) ← collectFile path.getString model.getString f.getNat budget
  return toExpr b

/-- Its domain. -/
elab "comprehended% " path:str model:str f:num : term => do
  let (_, _, d, _) ← collectFile path.getString model.getString f.getNat budget
  return toExpr d

/-- An operand of the operator that a function is. -/
elab "operand% " path:str model:str f:num i:num : term => do
  let c ← assumeContextFile path.getString model.getString
  let some (.op _ es) := nth c.prog.funcs f.getNat | throwError "function {f.getNat} is no operator"
  let some e := es[i.getNat]? | throwError "no such operand"
  return toExpr e

/-- The entries of the key at place `i`. -/
elab "column% " path:str model:str f:num i:num : term => do
  let some column := (← columnsFile path.getString model.getString f.getNat)[i.getNat]? | throwError "no such key"
  return toExpr column

/-- The entry at place `j` of the key at place `i`. -/
elab "entry% " path:str model:str f:num i:num j:num : term => do
  let columns ← columnsFile path.getString model.getString f.getNat
  let some entry := columns[i.getNat]?.bind (·[j.getNat]?) | throwError "no such entry"
  return toExpr entry

/-- What the comprehension keeps of the tables that start with the picked entries. The body of the function is evaluated
with `spent` less than `budget`. -/
elab "kept% " path:str model:str f:num spent:num "[" picks:num,* "]" : term => do
  let (c, n, _, b) ← collectFile path.getString model.getString f.getNat (budget - spent.getNat)
  let columns ← columnsFile path.getString model.getString f.getNat
  let picked := (columns.zip (numbers picks)).filterMap fun (column, i) => column[i]?
  match sift (fun t => evalU c.prog n [t] b) (columns.drop picked.length) picked with
  | .ok xs => return toExpr xs
  | _ => throwError "a fault or a gap"

/-- The function at place `i` of the list, in the table. -/
elab "pred% " path:str model:str i:num : term => do
  let c ← assumeContextFile path.getString model.getString
  let some a := c.assumptions[i.getNat]? | throwError "no such assumption"
  return toExpr a.pred

end F0.V11

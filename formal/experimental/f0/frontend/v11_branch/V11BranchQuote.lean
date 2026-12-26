import V11BranchCert
import V11PastQuote

/-!
# Quoting properties of branching time and their certificates

As in `V11PastQuote`, this only writes literals. The kernel checks each context against `readW`, and each certificate by
the functions of `V11BranchCert`. A certificate file has, for each property that is judged here, the numbers of the states,
and for one that fails also what shows it.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Branch
deriving instance ToExpr for JudgedW
deriving instance ToExpr for BranchContext
deriving instance ToExpr for Marks
deriving instance ToExpr for Failing

/-- What `readW` gives for a model of an exported graph. -/
elab "branched% " path:str model:str : term => do
  let _ ← temporalContextFile path.getString model.getString
  match readW (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error _ => throwError "properties: no meaning"

/-! ## The file -/

partial def Marks.toJson : Marks → Json
  | .leaf => .null
  | .two l r => .arr #[l.toJson, r.toJson]
  | .ranked r m => .mkObj [("ranks", r.toJson fun (n : Nat) => Lean.toJson n), ("below", m.toJson)]

partial def Marks.ofJson : Json → Except String Marks
  | .null => .ok .leaf
  | .arr #[l, r] => do pure (.two (← ofJson l) (← ofJson r))
  | j => do pure (.ranked (← Map.ofJson fromJson? (← j.getObjVal? "ranks")) (← ofJson (← j.getObjVal? "below")))

def Failing.toJson : Failing → Json
  | .start v => .mkObj [("start", v.toJson)]
  | .path tr => .mkObj [("path", .arr (tr.map V.toJson).toArray)]
  | .run l => .mkObj [("run", l.toJson)]

def Failing.ofJson (j : Json) : Except String Failing :=
  match j.getObjVal? "start", j.getObjVal? "path", j.getObjVal? "run" with
  | .ok v, .error _, .error _ => do pure (.start (← V.ofJson v))
  | .error _, .ok (.arr vs), .error _ => do pure (.path (← vs.toList.mapM V.ofJson))
  | .error _, .error _, .ok l => do pure (.run (← Loop.ofJson l))
  | _, _, _ => throw "failure"

elab "marks% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "marks" Marks.ofJson)

elab "failing% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "failing" Failing.ofJson)

end F0.V11

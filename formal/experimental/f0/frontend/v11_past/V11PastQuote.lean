import V11PastCert
import V11TemporalQuote

/-!
# Quoting properties of the past, deadlines and their certificates

As in `V11TemporalQuote`, this only writes literals. The kernel checks each context against `readP`, and each certificate by
the functions of `V11PastCert`. A certificate file has, for each property that is judged here, what proves it or a lasso
with the place where it fails.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Past
deriving instance ToExpr for Timed
deriving instance ToExpr for Kind
deriving instance ToExpr for JudgedP
deriving instance ToExpr for PastContext
deriving instance ToExpr for Memo
deriving instance ToExpr for Deadline
deriving instance ToExpr for Kept
deriving instance ToExpr for Miss

/-- What `readP` gives for a model of an exported graph. -/
elab "timely% " path:str model:str : term => do
  let _ ← temporalContextFile path.getString model.getString
  match readP (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error _ => throwError "properties: no meaning"

/-! ## The file -/

partial def Memo.toJson : Memo → Json
  | .leaf => .null
  | .node b l r => .arr #[.bool b, l.toJson, r.toJson]

partial def Memo.ofJson : Json → Except String Memo
  | .null => .ok .leaf
  | .arr #[.bool b, l, r] => do pure (.node b (← ofJson l) (← ofJson r))
  | _ => .error "history"

def Kept.toJson : Kept → Json
  | .past hs => .mkObj [("histories", hs.toJson fun ms => .arr (ms.map Memo.toJson).toArray)]
  | .due d => .mkObj [("changes", .num d.changes), ("left", d.left.toJson fun (n : Nat) => Lean.toJson n)]

def Kept.ofJson (j : Json) : Except String Kept :=
  match j.getObjVal? "histories" with
  | .ok hs => do
    pure (.past (← Map.ofJson (fun
      | .arr ms => ms.toList.mapM Memo.ofJson
      | _ => throw "histories") hs))
  | .error _ => do
    pure (.due ⟨← fromJson? (← j.getObjVal? "changes"), ← Map.ofJson fromJson? (← j.getObjVal? "left")⟩)

def missJson (l : Loop V) (x : Miss) : Json := .mkObj [("lasso", l.toJson), ("at", .num x.at_), ("far", .num x.far)]

def Miss.ofJson (j : Json) : Except String Miss := do
  pure ⟨← fromJson? (← j.getObjVal? "at"), ← fromJson? (← j.getObjVal? "far")⟩

elab "kept% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "kept" Kept.ofJson)

elab "broken% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "broken" fun j => j.getObjVal? "lasso" >>= Loop.ofJson)

elab "miss% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "broken" Miss.ofJson)

end F0.V11

import V11BehaviorCert
import V11FairRefineQuote

/-!
# Quoting contexts with one fairness for properties and requests

As in `V11FairRefineQuote`, this only writes literals, and the kernel checks each context against `readB`. The
certificates use `behaviorProof%` and `lasso%` for a property, `fairProof%` and `fairLasso%`
for a request.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Products
deriving instance ToExpr for Reading
deriving instance ToExpr for Goal
deriving instance ToExpr for BehaviorContext
deriving instance ToExpr for BehaviorProof

private def suffixParts (parts : Json) : Except String (List (Nodes × Empty)) := do
  (← parts.getArr?).toList.mapM fun e => do
    let nodes ← Map.ofJson fromJson? (← e.getObjVal? "nodes")
    pure (nodes, ← Empty.ofJson (← e.getObjVal? "empty"))

def BehaviorProof.ofJson (j : Json) : Except String BehaviorProof := do
  if let .arr items := j then
    return .products (.parts (← items.toList.mapM Proof.ofJson))
  let .ok parts := j.getObjVal? "suffixes" | return .products (.whole (← Proof.ofJson j))
  let ways ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
  return .suffixes ways (← suffixParts parts)

elab "behaviorProof% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "proof" BehaviorProof.ofJson)

/-- The same fair paths often serve consecutive properties. Reuse a
literal only after comparing the complete map, including all its steps. -/
private def quoteWays (previous : Option (Json × Expr)) (raw : Json) : Except String Expr := do
  if let some (old, value) := previous then
    if raw == old then return value
  return ShareCommon.shareCommon' (toExpr (← Map.ofJson Way.ofJson raw))

/-- Read the file once. Each property still supplies its own suffixes. -/
elab "behaviorProofs " path:str keys:str* : command => do
  let ns ← getCurrNamespace
  let j ← fileJson path.getString
  let mut previous := none
  for key in keys, n in [0:keys.size] do
    let (raw, ways, parts) ← entryOf j path.getString key.getString "proof" fun p => do
      let raw ← p.getObjVal? "ways"
      pure (raw, ← quoteWays previous raw, ← suffixParts (← p.getObjVal? "suffixes"))
    previous := some (raw, ways)
    let name := ns ++ Name.mkSimple s!"suffixProof{n}"
    let value := mkApp2 (mkConst ``BehaviorProof.suffixes) ways (ShareCommon.shareCommon' (toExpr parts))
    Command.liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := [], type := mkConst ``BehaviorProof, value, hints := .abbrev, safety := .safe }

def behaviorContextFile (path model : String) : TermElabM BehaviorContext := do
  let _ ← refineContextFile path model .finite
  match readB (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "behavior: {e}"
  | .error _ => throwError "behavior: no meaning"

/-- What `readB` gives for a model of an exported graph. -/
elab "behavior% " path:str model:str : term => do
  return toExpr (← behaviorContextFile path.getString model.getString)

end F0.V11

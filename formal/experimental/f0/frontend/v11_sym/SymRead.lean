import SymInduct

/-!
# Reading a symbolic certificate

`SymHint` writes a JSON file and `sym%` turns one entry of it into a term of the expected type. The
file follows the types: a constructor is an array of its place and its arguments, a list an array, a
pair an array of two, a model value what `V.toJson` gives. So one reader does for every type.

Nothing here searches and nothing here is trusted. The checkers look at every term it makes.
-/

namespace F0.V11.Sym
open Lean Elab Term Meta

private def natOf : Json → MetaM Nat
  | .num ⟨z, 0⟩ => pure z.toNat
  | j => throwError "not a place: {j.compress}"

/-- A field can repeat a whole proof in several places. Key it by its expected type
    as well as its JSON. Cache only outermost `Cert` values to keep hashing linear
    in the length of a chain of nested moves. -/
private partial def readShared (reuse : Bool) (type : Lean.Expr) (j : Json) :
    MonadCacheT (ExprStructEq × Json) Lean.Expr MetaM Lean.Expr := do
  if reuse && type.isAppOf ``Cert then
    return ← checkCache ((type : ExprStructEq), j) fun _ => readShared false type j
  let type ← whnf type
  let head := type.getAppFn
  let params := type.getAppArgs
  let .const name us := head | throwError "no reader for {type}"
  match name, j with
  | ``Nat, j => mkRawNatLit <$> natOf j
  | ``Int, .num ⟨z, 0⟩ => pure (toExpr z)
  | ``Bool, .bool b => pure (toExpr b)
  | ``PUnit, _ => pure (mkConst ``PUnit.unit us)
  | ``F0.V11.V, j => match V.ofJson j with
    | .ok v => pure (toExpr v)
    | .error e => throwError e
  | ``List, .arr js => do
    let nil := mkApp (mkConst ``List.nil us) params[0]!
    let cons := mkApp (mkConst ``List.cons us) params[0]!
    js.foldrM (fun j rest => do pure (mkApp2 cons (← readShared reuse params[0]! j) rest)) nil
  | ``Prod, .arr #[a, b] => do
    pure (mkApp4 (mkConst ``Prod.mk us) params[0]! params[1]! (← readShared reuse params[0]! a)
      (← readShared reuse params[1]! b))
  | _, .arr js => do
    let info ← getConstInfoInduct name
    let some place := js[0]? | throwError "no constructor"
    let some ctor := info.ctors[← natOf place]? | throwError "{name} has no such constructor"
    let mut term := mkAppN (mkConst ctor us) (params.take info.numParams)
    let made := (← getConstInfoCtor ctor).type.instantiateLevelParams info.levelParams us
    let mut rest ← instantiateForall made (params.take info.numParams)
    for j in js.toList.drop 1 do
      let .forallE _ d b _ := rest | throwError "{ctor} takes fewer arguments"
      term := mkApp term (← readShared reuse d j)
      rest := b
    if rest.isForall then throwError "{ctor} takes more arguments"
    pure term
  | _, j => throwError "{name}: {(j.compress.take 80).toString}"

/-- A term of this type from its JSON. The cache lives only for this field. -/
def readTerm (type : Lean.Expr) (j : Json) : MetaM Lean.Expr :=
  (readShared true type j).run

-- A subject reads several fields from the same large certificate. Keep one parse in
-- this environment only. Re-read the file and compare the whole text on every use.
private initialize lastCertificate : EnvExtension (Option (String × Json)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

private def readCertificate (path : String) : TermElabM Json := do
  let text ← IO.FS.readFile path
  if let some (previous, json) := lastCertificate.getState (← getEnv) then
    if text == previous then return json
  match Json.parse text with
  | .ok json =>
    -- Repeated subtrees need only one copy while the subject's terms are built.
    let json := ShareCommon.shareCommon' json
    modifyEnv fun env => lastCertificate.setState env (some (text, json))
    return json
  | .error e => throwError "{path}: {e}"

/-- An entry of a certificate file. Equal parts of the term are one object in memory. -/
elab "sym% " path:str key:str : term <= type => do
  let j ← match (← readCertificate path.getString).getObjVal? key.getString with
    | .ok j => pure j
    | .error e => throwError "{path.getString}: {e}"
  return ShareCommon.shareCommon' (← readTerm (← instantiateMVars type) j)

end F0.V11.Sym

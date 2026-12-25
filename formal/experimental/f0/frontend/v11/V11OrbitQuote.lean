import V11Cert
import V11OrbitCert

/-!
# Orbit certificates in files

The JSON that `V11OrbitSearch` writes, and the elaborators that read it back as literals. As in
`V11Cert`, nothing here is trusted: the kernel checks each literal, so an error can fail a proof and
cannot make a false one.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Grouping

private def listExpr (t : Expr) (es : List Expr) : Expr :=
  es.foldr (fun v e => mkApp3 (mkConst ``List.cons [0]) t v e) (mkApp (mkConst ``List.nil [0]) t)

private def rowType : Expr := mkApp (mkConst ``List [0]) (mkConst ``Shape)

partial def Shape.quote : Shape → Expr
  | .plain => mkConst ``Shape.plain
  | .atom => mkConst ``Shape.atom
  | .con rows => mkApp (mkConst ``Shape.con) <|
      listExpr rowType (rows.map fun r => listExpr (mkConst ``Shape) (r.map Shape.quote))
  | .seq s => mkApp (mkConst ``Shape.seq) s.quote
  | .set s => mkApp (mkConst ``Shape.set) s.quote
  | .map k v => mkApp2 (mkConst ``Shape.map) k.quote v.quote

instance : ToExpr Shape := ⟨Shape.quote, mkConst ``Shape⟩

private def natList : Expr := mkApp (mkConst ``List [0]) (mkConst ``Nat)
private def permExpr (σ : List Nat) : Expr := listExpr (mkConst ``Nat) (σ.map mkRawNatLit)
private def permsExpr (σs : List (List Nat)) : Expr := listExpr natList (σs.map permExpr)

partial def Reps.quote : Reps → Expr
  | .leaf => mkConst ``Reps.leaf
  | .node l v m r => mkApp4 (mkConst ``Reps.node) l.quote v.quote (permsExpr m) r.quote

instance : ToExpr Reps := ⟨Reps.quote, mkConst ``Reps⟩
instance : ToExpr Hop :=
  ⟨fun h => mkApp2 (mkConst ``Hop.mk) h.rep.quote (permExpr h.perm), mkConst ``Hop⟩

/-- What the search claims. A closed set has `starts`, `reps` and `count`; a counterexample has `hops`
and the lifted `trace`, last state first. -/
structure OrbitCertificate where
  model : String
  failure : Option SourceSem.Failure
  starts : List (List Nat) := []
  reps : List (V × List (List Nat)) := []
  count : Nat := 0
  hops : List Hop := []
  trace : List V := []

/-- The name of the evaluator and policy that a certificate was made for. -/
def orbitPolicy : String := "canonical-v11/orbit/1"

def OrbitCertificate.toJson (c : OrbitCertificate) : Json := .mkObj [
  ("policy", orbitPolicy), ("model", c.model), ("failure", (c.failure.map failureJson).getD .null),
  ("starts", Lean.toJson c.starts), ("count", .num c.count),
  ("reps", .arr (c.reps.map fun (v, m) => .mkObj [("v", v.toJson), ("moves", Lean.toJson m)]).toArray),
  ("hops", .arr (c.hops.map fun h => .mkObj [("v", h.rep.toJson), ("perm", Lean.toJson h.perm)]).toArray),
  ("trace", .arr (c.trace.map V.toJson).toArray)]

def OrbitCertificate.ofJson (j : Json) : Except String OrbitCertificate := do
  let p ← j.getObjValAs? String "policy"
  unless p == orbitPolicy do throw s!"certificate policy {p}, expected {orbitPolicy}"
  let .arr reps ← j.getObjVal? "reps" | throw "reps"
  let .arr hops ← j.getObjVal? "hops" | throw "hops"
  let .arr trace ← j.getObjVal? "trace" | throw "trace"
  let reps ← reps.toList.mapM fun r => do
    pure (← V.ofJson (← r.getObjVal? "v"), ← r.getObjValAs? (List (List Nat)) "moves")
  let hops ← hops.toList.mapM fun h => do
    pure ⟨← V.ofJson (← h.getObjVal? "v"), ← h.getObjValAs? (List Nat) "perm"⟩
  pure { model := ← j.getObjValAs? String "model", failure := ← failureOf (← j.getObjVal? "failure"),
         starts := ← j.getObjValAs? (List (List Nat)) "starts", count := ← j.getObjValAs? Nat "count",
         reps, hops, trace := ← trace.toList.mapM V.ofJson }

def orbitCertificate (path : String) : IO OrbitCertificate := do
  match Json.parse (← IO.FS.readFile path) >>= OrbitCertificate.ofJson with
  | .ok c => pure c
  | .error e => throw (.userError s!"{path}: {e}")

partial def buildReps : List (V × List (List Nat)) → Reps
  | [] => .leaf
  | vs =>
    let n := vs.length / 2
    match vs.drop n with
    | (v, m) :: rest => .node (buildReps (vs.take n)) v m (buildReps rest)
    | [] => .leaf

def orbitFile (path model : String) : TermElabM OrbitContext := do
  match readO (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "admission: {e}"
  | .error (.gap _) => throwError "gap"
  | .error (.stop _) => throwError "the model does not start"

elab "grouping% " path:str model:str : term => do
  return toExpr (← orbitFile path.getString model.getString).symmetry
elab "size% " path:str model:str : term => do
  return toExpr (← orbitFile path.getString model.getString).size
elab "shape% " path:str model:str : term => do
  return toExpr (← orbitFile path.getString model.getString).shape
elab "reps% " path:str : term => do return toExpr (buildReps (← orbitCertificate path.getString).reps)
elab "starts% " path:str : term => do return permsExpr (← orbitCertificate path.getString).starts
elab "count% " path:str : term => do return toExpr (← orbitCertificate path.getString).count
elab "hops% " path:str : term => do return toExpr (← orbitCertificate path.getString).hops
elab "lifted% " path:str : term => do return toExpr (← orbitCertificate path.getString).trace
elab "orbitfailure% " path:str : term => do
  let some f := (← orbitCertificate path.getString).failure | throwError "no failure"
  return toExpr f

end F0.V11

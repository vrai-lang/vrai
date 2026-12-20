import RustSearch
import SurfaceQuote
import Lean.Util.CollectAxioms

/- Quotation is a trusted input boundary, like SurfaceQuote. The kernel
   sees typed data, never a call to a partial JSON parser. In particular,
   the entire executed program travels with the rows. -/
namespace F0029.RustSearch
open Lean (Json mkConst mkApp toExpr)

deriving instance Lean.ToExpr for Lean.JsonNumber

private partial def quoteJson (raw : Json) : Lean.Expr :=
  let _ : Lean.ToExpr Json := { toTypeExpr := mkConst ``Json, toExpr := quoteJson }
  match raw with
  | .null => mkConst ``Json.null
  | .bool b => mkApp (mkConst ``Json.bool) (toExpr b)
  | .num n => mkApp (mkConst ``Json.num) (toExpr n)
  | .str s => mkApp (mkConst ``Json.str) (toExpr s)
  | .arr xs => mkApp (mkConst ``Json.arr) (toExpr xs)
  | .obj kv => mkApp (mkConst ``Json.mkObj) (toExpr kv.toList)

private instance : Lean.ToExpr Json where
  toTypeExpr := mkConst ``Json
  toExpr := quoteJson

deriving instance Lean.ToExpr for SpockIR.Ty
deriving instance Lean.ToExpr for SpockIR.Field
deriving instance Lean.ToExpr for SpockIR.Ctor
deriving instance Lean.ToExpr for SpockIR.TypeDefKind
deriving instance Lean.ToExpr for SpockIR.TypeDef
deriving instance Lean.ToExpr for SpockIR.Local
deriving instance Lean.ToExpr for SpockIR.UnOp
deriving instance Lean.ToExpr for SpockIR.BinOp
deriving instance Lean.ToExpr for SpockIR.Builtin
deriving instance Lean.ToExpr for SpockIR.Pattern
deriving instance Lean.ToExpr for SpockIR.Expr, SpockIR.Domain, SpockIR.PathStep, SpockIR.ExprKind
deriving instance Lean.ToExpr for SpockIR.Step
deriving instance Lean.ToExpr for SpockIR.Const
deriving instance Lean.ToExpr for SpockIR.Function
deriving instance Lean.ToExpr for SpockIR.Action
deriving instance Lean.ToExpr for SpockIR.Fairness
deriving instance Lean.ToExpr for SpockIR.Refinement
deriving instance Lean.ToExpr for SpockIR.Model
deriving instance Lean.ToExpr for SpockIR.Program
deriving instance Lean.ToExpr for SpockIR.Val
deriving instance Lean.ToExpr for CertifiedRun.Identity
deriving instance Lean.ToExpr for CertifiedRun.Site
deriving instance Lean.ToExpr for CertifiedRun.Sites
deriving instance Lean.ToExpr for Request
deriving instance Lean.ToExpr for Answer
deriving instance Lean.ToExpr for Observation
deriving instance Lean.ToExpr for Packet
deriving instance Lean.ToExpr for Result

/-- Quote one private input. Evaluation proposes the result. The
    consumer must still prove it on the same quoted packet. -/
elab "rustCapture%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Json.parse raw >>= decode)
  let result ← IO.ofExcept (inspect p)
  return toExpr (p,result)

def matchesResult (p : Packet) (r : Result) : Bool :=
  match inspect p with
  | .ok actual => decide (actual = r)
  | .error _ => false

theorem matchesResult_sound {p : Packet} {r : Result} (h : matchesResult p r = true) :
    Established p r := by
  unfold matchesResult at h
  cases e : inspect p with
  | error msg => rw [e] at h; cases h
  | ok actual =>
    rw [e] at h
    have equal : actual = r := of_decide_eq_true h
    exact equal ▸ inspect_sound e

#print axioms Links.translated
#print axioms validate
#print axioms matchesResult_sound

run_cmd do
  for decl in [``replay_ok, ``Links.translated, ``validate, ``check, ``refuse_mismatch,
      ``refuse_disagreement, ``verify_sound, ``matchesResult_sound] do
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}"

open Lean (Json toJson)

def response (p : Packet) (r : Result) : Json :=
  let result := match r with
    | .closure n => Json.mkObj [("kind", .str "closure"), ("entries", toJson n)]
    | .invariant name i slot n =>
      Json.mkObj [("kind", .str "invariant"), ("name", .str name),
        ("occurrence", toJson i), ("slot", toJson slot), ("traceStates", toJson n)]
  Json.mkObj [("model", .str p.id.model), ("run", .str p.id.run), ("result", result)]

def importGraph (env : Lean.Environment) : Json := Id.run do
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  return toJson rows

end F0029.RustSearch

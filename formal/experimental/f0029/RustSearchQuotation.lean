import RustSearchValidation
import SurfaceQuote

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

/-- Both providers re-read the packet at the gate. A proposed result
    becomes usable only after the kernel checks the quoted pair. -/
def quoteCapture (propose : Packet → Except String Result) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Json.parse raw >>= decode)
  let result ← IO.ofExcept (propose p)
  return toExpr (p,result)

open Lean (toJson)

def response (p : Packet) (r : Result) : Json :=
  let result := match r with
    | .closure n => Json.mkObj [("kind", .str "closure"), ("entries", toJson n)]
    | .deadlock n => Json.mkObj [("kind", .str "deadlock"), ("traceStates", toJson n)]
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

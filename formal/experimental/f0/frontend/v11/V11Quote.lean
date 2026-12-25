import V11Constrain
import V11Replay
import SemQuote
import Lean.Elab.Command

/-!
# Quoting programs and certificates

These elaborators only write literals. The kernel checks every literal against `read` or
against the program, so an error here can fail a proof and cannot make a false one.
-/

namespace F0.V11
open Lean

deriving instance ToExpr for SourceSem.Failure
deriving instance ToExpr for F0.Canonical.Coverage

partial def V.quote : V → Expr
  | .bool b => mkApp (mkConst ``V.bool) (toExpr b)
  | .int z => mkApp (mkConst ``V.int) (toExpr z)
  | .con i vs => mkApp2 (mkConst ``V.con) (mkRawNatLit i) (all vs)
  | .list vs => mkApp (mkConst ``V.list) (all vs)
where
  all (vs : List V) : Expr := vs.foldr
    (fun v e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``V) v.quote e)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``V))

instance : ToExpr V := ⟨V.quote, mkConst ``V⟩

deriving instance ToExpr for F0.V11.Arith
deriving instance ToExpr for F0.V11.Rel
deriving instance ToExpr for F0.V11.Ieee.Width
deriving instance ToExpr for F0.V11.Ieee.Op
deriving instance ToExpr for F0.V11.Op

private def list (t : Expr) (es : List Expr) : Expr :=
  es.foldr (fun v e => mkApp3 (mkConst ``List.cons [0]) t v e) (mkApp (mkConst ``List.nil [0]) t)

partial def Ty.quote : Ty → Expr
  | .never => mkConst ``Ty.never
  | .bool => mkConst ``Ty.bool
  | .int => mkConst ``Ty.int
  | .nat => mkConst ``Ty.nat
  | .rat => mkConst ``Ty.rat
  | .char => mkConst ``Ty.char
  | .text => mkConst ``Ty.text
  | .float w => mkApp (mkConst ``Ty.float) (mkRawNatLit w)
  | .range a b => mkApp2 (mkConst ``Ty.range) (toExpr a) (toExpr b)
  | .bits s w => mkApp2 (mkConst ``Ty.bits) (toExpr s) (mkRawNatLit w)
  | .data i => mkApp (mkConst ``Ty.data) (mkRawNatLit i)
  | .opt t => mkApp (mkConst ``Ty.opt) t.quote
  | .set t => mkApp (mkConst ``Ty.set) t.quote
  | .seq t => mkApp (mkConst ``Ty.seq) t.quote
  | .map k v => mkApp2 (mkConst ``Ty.map) k.quote v.quote
  | .res t e => mkApp2 (mkConst ``Ty.res) t.quote e.quote
  | .tuple ts => mkApp (mkConst ``Ty.tuple) (list (mkConst ``Ty) (ts.map Ty.quote))

instance : ToExpr Ty := ⟨Ty.quote, mkConst ``Ty⟩

partial def Pat.quote : Pat → Expr
  | .wild => mkConst ``Pat.wild
  | .bind => mkConst ``Pat.bind
  | .lit v => mkApp (mkConst ``Pat.lit) v.quote
  | .con i ps => mkApp2 (mkConst ``Pat.con) (mkRawNatLit i) (list (mkConst ``Pat) (ps.map Pat.quote))
  | .or ps => mkApp (mkConst ``Pat.or) (list (mkConst ``Pat) (ps.map Pat.quote))

private def core := mkConst ``Core
private def act := mkConst ``Act
private def guard_ := mkApp (mkConst ``Option [0]) core

private def armType (t : Expr) : Expr :=
  mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Pat) (mkApp2 (mkConst ``Prod [0, 0]) guard_ t)

private def armExpr (t p g b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Pat) (mkApp2 (mkConst ``Prod [0, 0]) guard_ t) p
    (mkApp4 (mkConst ``Prod.mk [0, 0]) guard_ t g b)

private def guardExpr : Option Expr → Expr
  | some e => mkApp2 (mkConst ``Option.some [0]) core e
  | none => mkApp (mkConst ``Option.none [0]) core

mutual
partial def Core.quote : Core → Expr
  | .lit v => mkApp (mkConst ``Core.lit) v.quote
  | .var i => mkApp (mkConst ``Core.var) (mkRawNatLit i)
  | .op o as => mkApp2 (mkConst ``Core.op) (toExpr o) (list core (as.map Core.quote))
  | .con i as => mkApp2 (mkConst ``Core.con) (mkRawNatLit i) (list core (as.map Core.quote))
  | .list as => mkApp (mkConst ``Core.list) (list core (as.map Core.quote))
  | .ite c t e => mkApp3 (mkConst ``Core.ite) c.quote t.quote e.quote
  | .let_ a b => mkApp2 (mkConst ``Core.let_) a.quote b.quote
  | .call f as => mkApp2 (mkConst ``Core.call) (mkRawNatLit f) (list core (as.map Core.quote))
  | .all a b => mkApp2 (mkConst ``Core.all) a.quote b.quote
  | .exists_ a b => mkApp2 (mkConst ``Core.exists_) a.quote b.quote
  | .choose a b => mkApp2 (mkConst ``Core.choose) a.quote b.quote
  | .collect a b => mkApp2 (mkConst ``Core.collect) a.quote b.quote
  | .match_ e arms => mkApp2 (mkConst ``Core.match_) e.quote <| list (armType core) <|
      arms.map fun (p, g, b) => armExpr core p.quote (guardExpr (g.map Core.quote)) b.quote
  | .store t e => mkApp2 (mkConst ``Core.store) t.quote e.quote
  | .enabled a => mkApp (mkConst ``Core.enabled) a.quote
  | .unused => mkConst ``Core.unused
partial def Act.quote : Act → Expr
  | .ret e => mkApp (mkConst ``Act.ret) e.quote
  | .require c a => mkApp2 (mkConst ``Act.require) c.quote a.quote
  | .let_ e a => mkApp2 (mkConst ``Act.let_) e.quote a.quote
  | .ite c a b => mkApp3 (mkConst ``Act.ite) c.quote a.quote b.quote
  | .any d a => mkApp2 (mkConst ``Act.any) d.quote a.quote
  | .arms as => mkApp (mkConst ``Act.arms) (list act (as.map Act.quote))
  | .call f as => mkApp2 (mkConst ``Act.call) (mkRawNatLit f) (list core (as.map Core.quote))
  | .bind a b => mkApp2 (mkConst ``Act.bind) a.quote b.quote
  | .match_ p e arms => mkApp3 (mkConst ``Act.match_) (toExpr p) e.quote <| list (armType act) <|
      arms.map fun (p, g, b) => armExpr act p.quote (guardExpr (g.map Core.quote)) b.quote
  | .unused => mkConst ``Act.unused
end

instance : ToExpr Core := ⟨Core.quote, core⟩
instance : ToExpr Act := ⟨Act.quote, act⟩

deriving instance ToExpr for Prog
deriving instance ToExpr for Program
deriving instance ToExpr for FilterKind
deriving instance ToExpr for Filter
deriving instance ToExpr for Constraint
deriving instance ToExpr for Context

partial def Tree.quote : Tree → Expr
  | .leaf => mkConst ``Tree.leaf
  | .node l v r => mkApp3 (mkConst ``Tree.node) l.quote v.quote r.quote

instance : ToExpr Tree := ⟨Tree.quote, mkConst ``Tree⟩

end F0.V11

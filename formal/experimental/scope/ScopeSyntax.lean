import Surface.Syntax

/-!
# Source nodes in preorder

A uniform view of the Surface tree, so that every scope rule is a test on one node. The
traversal reads only the parsed syntax. It counts nesting: a node `k` levels below its root
is visited with `depth - k` levels left, and a node reached with none left is a `cut`,
the witness of the syntactic depth bound. Nothing below a cut is inspected.
-/

namespace Scope
open Surface

inductive Node where
  | expr (e : Expr)
  | block (b : Block)
  | stmt (s : Stmt)
  | binder (b : Binder)
  | ty (t : TypeExpr)
  | arg (a : Arg)

def Node.span : Node → Span
  | .expr (.mk _ s) | .block (.mk _ _ s) | .binder (.mk _ _ s) | .ty (.mk _ s) => s
  | .stmt (.let_ _ _ _ s) | .stmt (.require _ s) | .stmt (.requireLet _ _ s) => s
  | .arg (.mk _ (.mk _ s)) => s

/-- The direct children of a node, in source order. Every constructor is listed. -/
def Node.children : Node → List Node
  | .expr (.mk k _) =>
    match k with
    | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _
    | .selfValue | .hole => []
    | .genericPath _ ts _ => ts.map .ty
    | .tuple es | .set es | .seq es => es.map .expr
    | .setOf v bs f | .seqOf v bs f => .expr v :: bs.map .binder ++ (f.map .expr).toList
    | .map ps => ps.flatMap fun (a, b) => [.expr a, .expr b]
    | .mapOf a b bs => .expr a :: .expr b :: bs.map .binder
    | .struct _ ts fs base =>
      ts.map .ty ++ fs.filterMap (fun f => f.2.map .expr) ++ (base.map .expr).toList
    | .call f args => .expr f :: args.map .arg
    | .method r _ args => .expr r :: args.map .arg
    | .field b _ | .component b _ _ | .unary _ b | .try_ b => [.expr b]
    | .index a b | .binary _ a b | .range a b _ => [.expr a, .expr b]
    | .if_ c t o => .expr c :: .block t :: (o.map .expr).toList
    | .match_ s arms => .expr s :: arms.map fun (.mk _ b _) => .expr b
    | .guardedMatch s arms =>
      .expr s :: arms.flatMap fun (Arm.mk _ b _, g) => .expr b :: (g.map .expr).toList
    | .block b | .within _ b => [.block b]
    | .quant _ bs b => bs.map .binder ++ [.block b]
    | .any bs (.arms es) => bs.map .binder ++ es.map .expr
    | .any bs (.block b) => bs.map .binder ++ [.block b]
    | .random _ s b => [.expr s, .block b]
    | .closure ps b => ps.map (fun (Param.mk _ t _) => .ty t) ++ [.expr b]
    | .lambda _ ps r b =>
      ps.filterMap (fun (ClosureParam.mk _ t _) => t.map .ty) ++ (r.map .ty).toList ++ [.expr b]
  | .block (.mk ss t _) => ss.map .stmt ++ [.expr t]
  | .stmt (.let_ _ t v _) => (t.map .ty).toList ++ [.expr v]
  | .stmt (.require c _) => [.expr c]
  | .stmt (.requireLet _ v _) => [.expr v]
  | .binder (.mk _ (.in_ e) _) => [.expr e]
  | .binder (.mk _ (.type t) _) => [.ty t]
  | .ty (.mk k _) =>
    match k with
    | .path _ args | .anyTrait _ args | .tuple args => args.map .ty
    | .fnType ps r => ps.map .ty ++ [.ty r]
    | .range lo hi _ => [.expr lo, .expr hi]
  | .arg (.mk _ v) => [.expr v]

inductive Visit where
  | node (n : Node)
  | cut (span : Span)

/-- Preorder with a nesting budget. -/
def preorder : Nat → Node → List Visit
  | 0, n => [.cut n.span]
  | k + 1, n => .node n :: n.children.flatMap (preorder k)

/-- The nesting of a tree: the least budget that leaves no cut. -/
def nesting : Node → Nat → Nat
  | _, 0 => 0
  | n, fuel + 1 => 1 + (n.children.map (nesting · fuel)).foldl max 0

end Scope

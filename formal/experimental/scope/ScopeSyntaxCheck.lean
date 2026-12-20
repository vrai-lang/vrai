import Lean
import ScopeClassify

/-!
# The traversal checked against the syntax declarations

`Sub` and `Root` were written by hand from `Surface.Syntax`. This module checks the two
traversals they justify against the declarations themselves. A metaprogram reads the
constructors of the Surface inductives from the environment. Through `List`, `Option`,
pairs and every Surface inductive that holds syntax, it builds sample values in which each
field that holds an expression, block, statement, binder, type or argument carries a
marker with its own span. For each sample it then states, as a theorem checked by the
kernel, that the traversal lists every marker:

* `children_listed`: for each of the six node kinds, `Node.children` lists every marker of
  the node's fields;
* `item_roots_listed`: for each item, `itemBodySites` visits every marker of the item's
  fields, unless the item is skipped, as `itemSkipped` lists and `skipped_refused` justifies.

A field added to the syntax gets a marker the traversal does not list, so the theorem fails
to elaborate. Sampling varies one field at a time over each of its constructors, from a base value whose
lists are empty and whose options are `none`.
-/

namespace Scope.SyntaxCheck
open Lean Meta Elab Command Scope

def nodeTypes : List Name :=
  [``Surface.Expr, ``Surface.Block, ``Surface.Stmt, ``Surface.Binder, ``Surface.TypeExpr,
   ``Surface.Arg]

def mentionsNode (ty : Expr) : Bool :=
  (ty.find? fun e => e.constName?.any nodeTypes.contains).isSome

/-- Whether a type reaches a node type anywhere: after unfolding definitions, in its
arguments or, for any inductive, in its constructors' field types. -/
partial def reachesNode (visited : List Name) (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  if mentionsNode ty then return true
  let some n := ty.getAppFn.constName? | return false
  if visited.contains n then return false
  let some (.inductInfo info) := (← getEnv).find? n | return false
  let params := ty.getAppArgs.extract 0 info.numParams
  info.ctors.anyM fun c => do
    let cty ← instantiateForall
      ((← getConstInfo c).instantiateTypeLevelParams ty.getAppFn.constLevels!) params
    forallTelescope cty fun xs _ => xs.anyM fun x => do reachesNode (n :: visited) (← inferType x)

/-- Whether a field type holds syntax. It fails closed: definitions are unfolded first, and
a type that reaches a node type through anything but `List`, `Option`, pairs and Surface
inductives is an error, since the sampler could not put a marker in it. -/
partial def holdsNode (visited : List Name) (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  let unknown : MetaM Bool := do
    if ← reachesNode [] ty then throwError "the sampler cannot reach syntax inside {ty}"
    return false
  match ty.getAppFn.constName? with
  | none => unknown
  | some n =>
    if nodeTypes.contains n then return true
    if n == ``List || n == ``Option || n == ``Prod then
      return (← ty.getAppArgs.anyM (holdsNode visited))
    if visited.contains n then return false
    if !(`Surface).isPrefixOf n then unknown else
    let some (.inductInfo info) := (← getEnv).find? n | unknown
    info.ctors.anyM fun c => do
      forallTelescope (← getConstInfo c).type fun xs _ =>
        xs.anyM fun x => do holdsNode (n :: visited) (← inferType x)

abbrev M := StateRefT Nat MetaM

def fresh : M Nat := modifyGet fun k => (k, k + 1)

def span (k : Nat) : Expr := mkApp2 (mkConst ``Surface.Span.mk) (mkNatLit k) (mkNatLit k)

def dflt (ty : Expr) : MetaM Expr := mkAppOptM ``Inhabited.default #[ty, none]

/-- A value of a field type that holds no syntax: its `Inhabited` default, or else the
first constructor with the fewest fields, built from defaults. -/
partial def defaultOf (ty : Expr) : MetaM Expr := do
  try dflt ty catch _ =>
    let args := ty.getAppArgs
    match ty.getAppFn.constName? with
    | some ``List => mkListLit args[0]! []
    | some ``Option => mkNone args[0]!
    | some ``Prod => mkAppM ``Prod.mk #[← defaultOf args[0]!, ← defaultOf args[1]!]
    | some n =>
      let some (.inductInfo info) := (← getEnv).find? n | throwError "no default for {ty}"
      let ctors ← info.ctors.mapM fun c => do
        let tys ← forallTelescope (← getConstInfo c).type fun xs _ => xs.mapM inferType
        return (c, tys)
      let some (c, tys) := ctors.foldl (fun best x => match best with
          | some b => if x.2.size < b.2.size then some x else some b
          | none => some x) none | throwError "no constructor for {ty}"
      return mkAppN (mkConst c) (← tys.mapM defaultOf)
    | none => throwError "no default for {ty}"

/-- A node value whose span starts at `k`. -/
def marker (n : Name) (k : Nat) : MetaM Expr := do
  let e := mkApp2 (mkConst ``Surface.Expr.mk) (mkConst ``Surface.ExprKind.hole) (span k)
  if n == ``Surface.Expr then return e
  if n == ``Surface.TypeExpr then
    return mkApp2 (mkConst ``Surface.TypeExpr.mk)
      (mkApp (mkConst ``Surface.TypeExprKind.tuple) (← mkListLit (mkConst ``Surface.TypeExpr) [])) (span k)
  if n == ``Surface.Block then
    return mkApp3 (mkConst ``Surface.Block.mk) (← mkListLit (mkConst ``Surface.Stmt) [])
      (← dflt (mkConst ``Surface.Expr)) (span k)
  if n == ``Surface.Stmt then
    return mkApp2 (mkConst ``Surface.Stmt.require) (← dflt (mkConst ``Surface.Expr)) (span k)
  if n == ``Surface.Binder then
    return mkApp3 (mkConst ``Surface.Binder.mk) (← dflt (mkConst ``Surface.Pattern))
      (mkApp (mkConst ``Surface.Domain.type) (← dflt (mkConst ``Surface.TypeExpr))) (span k)
  return mkApp2 (mkConst ``Surface.Arg.mk) (← mkNone (mkConst ``Surface.Ident)) e

mutual
  /-- Samples of a field type, with the markers each holds. Node types are leaves. -/
  partial def samples (ty : Expr) : M (List (Expr × List Nat)) := do
    let args := ty.getAppArgs
    match ty.getAppFn.constName? with
    | some n =>
      if nodeTypes.contains n then
        let k ← fresh
        return [(← marker n k, [k])]
      -- The empty list and `none` come first, so that a base value carries no marker
      -- and no field of it can make the whole sample skipped.
      else if n == ``List then
        return (← mkListLit args[0]! [], []) ::
          (← (← samples args[0]!).mapM fun (e, ks) => do return (← mkListLit args[0]! [e], ks))
      else if n == ``Option then
        return (← mkNone args[0]!, []) ::
          (← (← samples args[0]!).mapM fun (e, ks) => do return (← mkSome args[0]! e, ks))
      else if n == ``Prod then
        let sa ← samples args[0]!
        let sb ← samples args[1]!
        let (a0, ka) := sa.head!
        let (b0, kb) := sb.head!
        let left ← sa.mapM fun (a, ks) => do return (← mkAppM ``Prod.mk #[a, b0], ks ++ kb)
        let right ← sb.tail.mapM fun (b, ks) => do return (← mkAppM ``Prod.mk #[a0, b], ka ++ ks)
        return left ++ right
      else if ← holdsNode [] ty then expand n
      else return [(← defaultOf ty, [])]
    | none => return [(← defaultOf ty, [])]

  /-- Samples of an inductive's own constructors, one field varied at a time. -/
  partial def expand (n : Name) : M (List (Expr × List Nat)) := do
    let some (.inductInfo info) := (← getEnv).find? n | throwError "not an inductive: {n}"
    let mut out := #[]
    for c in info.ctors do
      let cty := (← getConstInfo c).type
      let tys ← (forallTelescope cty fun xs _ => xs.mapM inferType : MetaM (Array Expr))
      let fields ← tys.mapM samples
      let base := fields.map (·.head!)
      out := out.push (mkAppN (mkConst c) (base.map (·.1)), base.toList.flatMap (·.2))
      for i in [0:fields.size] do
        for s in fields[i]!.tail do
          let args := base.set! i s
          out := out.push (mkAppN (mkConst c) (args.map (·.1)), args.toList.flatMap (·.2))
    return out.toList
end

def listed (n : Node) (ks : List Nat) : Bool :=
  ks.all fun k => (n.children.map (·.span.lo)).contains k

def allListed (ps : List (Node × List Nat)) : Bool := ps.all fun (n, ks) => listed n ks

/-- Items whose fields no traversal reads. Test items are not part of a model check; use
items, trait, spec and interface items and trait impls are refused (`skipped_refused` and
the `use` site); models are read through their entries. -/
def itemSkipped : Surface.Item → Bool
  | .test _ | .use _ | .trait _ | .spec _ | .model _ | .interface _ => true
  | .impl i => i.traitPath.isSome || !i.traitArgs.isEmpty
  | _ => false

theorem skipped_refused (d : Decls) (p : Nat) :
    ∀ it : Surface.Item, itemSkipped it = true → (∀ t, it ≠ .test t) → (∀ u, it ≠ .use u) →
      (∀ m, it ≠ .model m) → itemTest it d p ≠ none
  | .trait _, _, _, _, _ | .spec _, _, _, _, _ | .interface _, _, _, _, _ => by simp [itemTest]
  | .impl i, h, _, _, _ => by
    simp only [itemSkipped] at h
    simp only [itemTest]
    split <;> simp_all
  | .test t, _, ht, _, _ => absurd rfl (ht t)
  | .use u, _, _, hu, _ => absurd rfl (hu u)
  | .model m, _, _, _, hm => absurd rfl (hm m)
  | .const _, h, _, _, _ | .type _, h, _, _, _ | .struct _, h, _, _, _ | .fn _, h, _, _, _ => by
    simp [itemSkipped] at h

def emptyDecls : Decls :=
  { state := "", helpers := [], preds := [], closed := [], ctors := [], generic := none,
    genericFns := [], reach := [] }

def rootSpans (it : Surface.Item) : List Nat :=
  (itemBodySites ⟨1⟩ emptyDecls it).filterMap fun
    | .node _ n => some n.span.lo
    | _ => none

/-- The item, and for an impl also its one-parameter form, which `itemBodySites` walks on
its generic branch. -/
def branches : Surface.Item → List Surface.Item
  | .impl i => [.impl i, .impl { i with typeParams := [default] }]
  | it => [it]

def itemListed (it : Surface.Item) (ks : List Nat) : Bool :=
  (branches it).all fun b => itemSkipped b || ks.all (rootSpans b).contains

def allItemsListed (ps : List (Surface.Item × List Nat)) : Bool := ps.all fun (it, ks) => itemListed it ks

def natList (ks : List Nat) : MetaM Expr := mkListLit (mkConst ``Nat) (ks.map mkNatLit)

/-- Add `name : f samples = true`, checked by the kernel. -/
def addCheck (name : Name) (elem : Expr) (f : Name) (ss : List (Expr × List Nat)) :
    MetaM Unit := do
  let pairTy ← mkAppM ``Prod #[elem, mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)]
  let pairs ← ss.mapM fun (e, ks) => do mkAppM ``Prod.mk #[e, ← natList ks]
  let list ← mkListLit pairTy pairs
  let ty ← mkEq (mkApp (mkConst f) list) (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let thm : TheoremVal := ⟨⟨name, [], ty⟩, value, [name]⟩
  addDecl (Declaration.thmDecl thm)

elab "#check_syntax_traversals" : command => liftTermElabM do
  let wrap : List (Name × Name) :=
    [(``Surface.Expr, ``Node.expr), (``Surface.Block, ``Node.block), (``Surface.Stmt, ``Node.stmt),
     (``Surface.Binder, ``Node.binder), (``Surface.TypeExpr, ``Node.ty), (``Surface.Arg, ``Node.arg)]
  let (nodes, k) ← (wrap.flatMapM fun (t, w) => do
      return (← expand t).map fun ((e, ks) : Expr × List Nat) => (mkApp (mkConst w) e, ks)).run 1
  let (items, k') ← (expand ``Surface.Item).run k
  if nodes.isEmpty || items.isEmpty || nodes.all (·.2.isEmpty) then
    throwError "no samples"
  addCheck `Scope.SyntaxCheck.children_listed (mkConst ``Node) ``allListed nodes
  addCheck `Scope.SyntaxCheck.item_roots_listed (mkConst ``Surface.Item) ``allItemsListed items
  logInfo m!"{nodes.length} node samples and {items.length} item samples, {k' - 1} markers"

#check_syntax_traversals

/-! Controls: Surface types whose syntax the sampler cannot reach. Each must be refused. -/

structure _root_.Surface.ArrayProbe where
  guards : Array Surface.Expr

abbrev _root_.Surface.Guards := Array Surface.Expr
structure _root_.Surface.AbbrevProbe where
  guards : Surface.Guards

def _root_.Surface.GuardList : Type := Array Surface.Expr
structure _root_.Surface.DefProbe where
  guards : Surface.GuardList

structure Outside where
  e : Surface.Expr
structure _root_.Surface.OutsideProbe where
  o : Outside

elab "#check_sampler_fails_closed" : command => liftTermElabM do
  for probe in [``Surface.ArrayProbe, ``Surface.AbbrevProbe, ``Surface.DefProbe,
      ``Surface.OutsideProbe] do
    let refused ← try
        discard <| holdsNode [] (mkConst probe)
        pure false
      catch _ => pure true
    unless refused do throwError "the sampler skipped syntax inside {probe}"

#check_sampler_fails_closed

end Scope.SyntaxCheck

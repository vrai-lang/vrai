import NumberStep
import NumberRead

/-!
# The programs of `count_read` as lifted programs

`count_lift p "graph.json" "model" "X" lo hi` follows `count_read p` with the same arguments. It declares

- `p.lifted` and `p.table`, one program for all numbers and one for the step properties, and `p.properties`;
- `p.matched`: for each number of the domain they are the two programs that the reader gives.

So with certificates for the two, `safe_for p.matched` is what `p.claimed` asks. The lifted programs are found by reading the source with the
constant as a local, as in `number_read`, and a wrong guess fails in the kernel. Where the reader computes with the number, `Lifted.at` does
too, and its comparisons are settled from the domain in the same way.
-/

abstract_constant F0.V11.icmp in F0.V11.Number.Lifted.at as F0.V11.Drop
abstract_constant F0.V11.Drop.mkOp in F0.V11.Drop.Number.Lifted.at as F0.V11.Fold

namespace F0.V11.Number
open Surface NumberStatementV11
open Lean Meta Elab Command
open F0.V11.Count (Eval Hooks)

theorem at_same {l : Lifted} {n : Int} : l.at n = Fold.Number.Lifted.at Drop.mkOp icmp l n := by
  rw [← Fold.Number.Lifted.at.same, ← Drop.Number.Lifted.at.same]

private def names (g : Graph) (m : String) : Except String (List String) := do
  let (plan, _) ← prepare g m
  return ((← listing plan m).map (·.names)).getD []

/-- The lifted program and table of a model, for a graph with the marker, and the step properties in force. -/
def liftedOf (g : Graph) (m x : String) (asked : Option Surface.Expr := none) : Except String (Lifted × Lifted × List StepProperty) := do
  let names ← names g m
  let l ← (← partsOf g m asked).lifted x
  let parts ← partsOf g m none (names.map (.step, ·))
  let some ks := F0.V11.numbered 0 names parts.more | throw "the step properties"
  return (l, ← parts.lifted x, ks)

/-- Evaluation of `l.at n`, with the comparisons settled from the hypotheses about `n`. -/
private def settled (l n : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (cmp, fold) := (mkConst ``icmp, mkConst ``Drop.mkOp)
  withLocalDeclD `cmp (← inferType cmp) fun c => do withLocalDeclD `cmpIs (← mkEq c cmp) fun cIs => do
  withLocalDeclD `fold (← inferType fold) fun f => do withLocalDeclD `foldIs (← mkEq f fold) fun fIs => do
    let unit := mkConst ``Unit
    let hooks : Hooks := { number := n, cmp := c, cmpIs := cIs, dom := unit, domIs := unit, run := unit, runIs := unit, fold := some (f, fIs) }
    let target := mkApp4 (mkConst ``Fold.Number.Lifted.at) f c l n
    let (v, p) ← ((Count.whole target).run (hooks, [])).run' {}
    let p ← mkExpectedTypeHint (← p.getDM (mkEqRefl v)) (← mkEq target v)
    let proof := mkAppN (← mkLambdaFVars #[c, cIs, f, fIs] p) #[cmp, ← mkEqRefl cmp, fold, ← mkEqRefl fold]
    return (v.replaceFVars #[c, f] #[cmp, fold], ← mkEqTrans (mkApp2 (mkConst ``at_same) l n) proof)

/-- `l.at n = some program`, by evaluation, with the domain where that needs it. -/
private def isAt (l n program : Lean.Expr) : MetaM Lean.Expr := do
  let some_ ← mkAppM ``Option.some #[program]
  let goal ← mkEq (mkApp2 (mkConst ``Lifted.at) l n) some_
  let same := fun (a b : Lean.Expr) => return match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
    | .ok r => r
    | .error _ => false
  if ← same goal.appFn!.appArg! some_ then return ← mkExpectedTypeHint (← mkEqRefl some_) goal
  let (v, p) ← settled l n
  unless ← same v some_ do throwError "the program has another shape for other numbers"
  mkEqTrans p (← mkExpectedTypeHint (← mkEqRefl some_) (← mkEq v some_))

/-- A proof of a statement that evaluates to a conjunction of equations between equal terms. -/
private partial def conjoined (p : Lean.Expr) : MetaM Lean.Expr := do
  let q ← Family.head p
  let proof ← match q.getAppFnArgs with
    | (``True, _) => pure (mkConst ``True.intro)
    | (``And, #[a, b]) => pure (mkApp4 (mkConst ``And.intro) a b (← conjoined a) (← conjoined b))
    | (``Eq, #[_, a, b]) => do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
    | _ => throwError "a type of the state has another form for other numbers"
  mkExpectedTypeHint proof p

elab "count_lift " p:ident path:str model:str const:str low:num high:num : command => liftTermElabM do
  let (m, x, ns) := (model.getString, const.getString, p.getId)
  let (lo, hi) := (Int.ofNat low.getNat, Int.ofNat high.getNat)
  let g ← readGraph path.getString
  let some o := ownerOf g m x | throwError "model {m} gives {x} no value, or its name is in two files"
  let (l, t, ks) ← match liftedOf (withNumber g o x marker) m x with
    | .ok r => pure r
    | .error e => throwError e
  let c := fun (x : Name) => mkConst (ns ++ x)
  let S := fun (n : Lean.Expr) => mkApp (c `context) n
  let base := fun (n : Lean.Expr) => mkApp (mkConst ``Context.base) (mkApp (mkConst ``StepContext.context) (S n))
  let table := fun (n : Lean.Expr) => mkApp (mkConst ``StepContext.table) (S n)
  let defs := fun (p : Lean.Expr → Lean.Expr) =>
    Lean.Expr.lam `n (mkConst ``Int) (mkApp (mkConst ``Prog.defs) (mkApp (mkConst ``Program.prog) (p (.bvar 0)))) .default
  let declare := Family.declare
  declare (ns ++ `lifted) (mkConst ``Lifted) (quoteLifted l (defs base)) false
  declare (ns ++ `table) (mkConst ``Lifted) (quoteLifted t (defs table)) false
  declare (ns ++ `properties) (← mkAppM ``List #[mkConst ``StepProperty]) (toExpr ks) false
  let int := mkConst ``Int
  let each := fun (q : Lean.Expr → MetaM Lean.Expr) => withLocalDeclD `n int fun n => do
    withLocalDeclD `low (← mkAppM ``LE.le #[toExpr lo, n]) fun low => do withLocalDeclD `high (← mkAppM ``LE.le #[n, toExpr hi]) fun high => do
      mkLambdaFVars #[n, low, high] (← q n)
  let first ← each fun n => do
    mkAppM ``And.intro #[← isAt (c `lifted) n (base n), ← conjoined (mkApp2 (mkConst ``Lifted.typed) (c `lifted) n)]
  let second ← each fun n => isAt (c `table) n (table n)
  let all := fun (q : Lean.Expr → MetaM Lean.Expr) => withLocalDeclD `n int fun n => do mkLambdaFVars #[n] (← Family.evaluated (← q n))
  let free ← all fun n => do
    mkEq (mkApp (mkConst ``Context.constraints) (mkApp (mkConst ``StepContext.context) (S n))) (toExpr ([] : List Constraint))
  let properties ← all fun n => mkEq (mkApp (mkConst ``StepContext.properties) (S n)) (c `properties)
  let init := fun (l : Lean.Expr) => do Family.evaluated (← mkEq (mkApp (mkConst ``Lifted.init) l) (c `start))
  let starts ← mkAppM ``And.intro #[← init (c `lifted), ← init (c `table)]
  let arguments := #[c `context, c `start, c `lifted, c `table, c `properties, toExpr lo, toExpr hi]
  declare (ns ++ `matched) (mkAppN (mkConst ``Matches) arguments)
    (mkAppN (mkConst ``Matches.mk) (arguments ++ #[first, second, free, properties, starts])) true

end F0.V11.Number

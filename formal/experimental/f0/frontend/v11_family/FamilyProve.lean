import FamilySafe

/-!
# The proof as one command

`family_safe p "graph.json" "model" "T"` comes after `family_read` with the same arguments, and takes nothing else. It declares:

- `p.safe`: `p.program N` starts and is safe, for all positive `N`;
- `p.every`: `FamilyClaim` for the source;
- `p.source`: `SourceStatementV11.Claim` for the source as it is, which follows from `p.every`.

The text of the program is `p.program` with `everyAtom` for the list of atoms, and the shape is the declared type of
the state. Neither is trusted: the kernel compares the text to `p.program` with `N` as a variable, and evaluates `checks`.
-/

namespace F0.V11.Family
open Surface FamilyStatementV11
open Lean Meta Elab Command

/-- The shape of a declared type, where `d` is the declaration of the type that varies. -/
def shapeOf (env : Env) (d : Nat) : Nat → Ty → MetaM Sh
  | 0, _ => throwError "the state type is too deep"
  | n + 1, t => match t with
    | .bool => pure .bool
    | .data i => do
      if i == d then return .atom
      let rows ← ofM "constructors" (signature env i)
      pure (.data (← rows.mapM fun row => row.mapM fun (_, t) => shapeOf env d n t))
    | .set t => return .set (← shapeOf env d n t)
    | .map k v => do
      unless sameTy depth k (.data d) do throwError "a map from another type than the one that varies"
      pure (.table (← shapeOf env d n v))
    | _ => throwError "the state holds a type that has no shape here"

mutual
partial def quoteSh : Sh → Lean.Expr
  | .bool => mkConst ``Sh.bool
  | .atom => mkConst ``Sh.atom
  | .data rows => mkApp (mkConst ``Sh.data) <| listExpr (mkApp (mkConst ``List [0]) (mkConst ``Sh)) <|
      rows.map fun r => listExpr (mkConst ``Sh) (r.map quoteSh)
  | .set s => mkApp (mkConst ``Sh.set) (quoteSh s)
  | .table s => mkApp (mkConst ``Sh.table) (quoteSh s)
partial def listExpr (t : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
  es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) t e l) (mkApp (mkConst ``List.nil [0]) t)
end

/-- Why the kernel finds no proof. -/
def explain (P fs ts S next init invs : Lean.Expr) : MetaM MessageData := do
  let some (_, b) := (← head (mkAppN (mkConst ``bound) #[fs, ts, S, next, init, invs])).app2? ``Option.some
    | return "no fixed number of atoms decides a step"
  let some b := (← head b).rawNatLit? | return "the number of atoms has no value"
  for k in List.range b do
    let k := mkRawNatLit (k + 1)
    unless (← head (mkAppN (mkConst ``startsWell) #[mkApp P k, invs, init])).isConstOf ``Bool.true do
      return m!"an invariant fails at the start with {k} atoms"
    unless (← head (mkAppN (mkConst ``stepsWell) #[mkApp P k, S, invs, k])).isConstOf ``Bool.true do
      return m!"the invariants are not preserved by a step that involves {k} atoms"
  return "the kernel refuses the text or the shape"

/-- See the head of this file. -/
elab "family_safe " p:ident path:str model:str T:str : command => liftTermElabM do
  let (m, T, ns) := (model.getString, T.getString, p.getId)
  let g ← graphAt path.getString
  let (n, new) ← markedParts g m T
  let program := new.program
  if program.deadlock then throwError "the model checks deadlock, which is not covered"
  if program.bounded then throwError "the state type has bounds, which are not covered"
  unless new.more.isEmpty do throwError "the model has constraints, which are not covered"
  -- The text, with the list of atoms left out.
  let marker := toExpr (Core.lit (.list ((List.range n).map fun i => .con i [])))
  let blank (e : Lean.Expr) := e.replace fun x => if x == marker then some (mkConst ``everyAtom) else none
  let (fs, ts) := (blank (toExpr program.prog.funcs), blank (toExpr program.prog.acts))
  -- The shape of a state.
  let d ← ofOption "type" (declAt new.env T)
  let (typed, _, _) ← match front (link new.env) (fun d => (.data d, false)) new.plan [] (entriesOf new.model) new.env new.defs with
    | .ok r => pure r
    | _ => throwError "state type"
  let S := quoteSh (← shapeOf new.env d 32 typed.state)
  let (P, K, init) := (mkConst (ns ++ `program), mkConst (ns ++ `constraints), mkConst (ns ++ `start))
  let (next, invs) := (mkRawNatLit program.next, toExpr program.invariants)
  let every (f : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N (mkConst ``Nat) fun N => do
    mkLambdaFVars #[N] (← evaluated (← f N))
  let part (field : Name) (e : Lean.Expr) := every fun N => do mkEq (← mkAppM field #[mkApp P N]) e
  let list (field f : Name) (e : Lean.Expr) := every fun N => do
    mkEq (← mkAppM field #[← mkAppM ``Program.prog #[mkApp P N]]) (← mkAppM f #[N, e])
  let uniform ← mkAppM ``Uniform.mk #[← list ``Prog.funcs ``fills fs, ← list ``Prog.acts ``fillAs ts, ← part ``Program.next next,
    ← part ``Program.invariants invs, ← part ``Program.bounded (mkConst ``Bool.false), ← part ``Program.deadlock (mkConst ``Bool.false)]
  let free ← every fun N => do mkEq (mkApp K N) (toExpr ([] : List Constraint))
  let check := mkAppN (mkConst ``checks) #[P, fs, ts, S, next, init, invs]
  let safe := mkAppN (mkConst ``safe_every) #[P, fs, ts, S, next, init, invs, K, uniform, free,
    ← evaluated (← mkEq check (mkConst ``Bool.true))]
  let goal ← safeGoal P K init
  try declare (ns ++ `safe) goal safe true
  catch _ => throwError "{m} is not proved for every {T}: {← explain P fs ts S next init invs}"
  -- The claims.
  let claimed := mkApp (mkConst (ns ++ `claimed)) (mkConst (ns ++ `safe))
  declare (ns ++ `every) (← inferType claimed) claimed true
  let [own] := domains g m T | throwError "atoms"
  let graph := mkConst (ns ++ `graph)
  let is ← evaluated (← mkEq (← mkAppM ``domains #[graph, toExpr m, toExpr T]) (toExpr [own]))
  let small ← evaluated (← mkEq (← mkAppM ``Nat.ble #[← mkAppM ``List.length #[toExpr own], mkConst ``budgetSet]) (mkConst ``Bool.true))
  let source ← mkAppM ``at_source #[mkConst (ns ++ `every), is, ← mkAppM ``Nat.le_of_ble_eq_true #[small]]
  declare (ns ++ `source) (← inferType source) source true

end F0.V11.Family

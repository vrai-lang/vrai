import V11Stage
import V11Graded

/-! Emit one open check for each kind of local obligation. Every generated
check is compared with its general form by the kernel. The writer has no role
in the statement or its proof. -/

namespace F0.V11.Replay
open Lean Elab
open SourceSem (Res)
open Lean.Elab.Term hiding mkConst

def both (x y : Bool) := x && y
def changing (v : V) (r : Run) : Res (List V) :=
  match r.whole with
  | .ok ws => .ok (ws.filter (!v.same ·))
  | .fault => .fault
  | .gap g => .gap g

def answer (r : Res V) : Res Bool :=
  match r with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "response predicate")
  | .fault => .fault
  | .gap g => .gap g

def owes (start goal : V → Res Bool) (changes : V → Res (List V)) (v : V) :=
  isOk (start v) && isOk (goal v) && (said (goal v) || match changes v with
    | .ok ws => !ws.isEmpty && ws.all fun w => said (goal w)
    | _ => false)

def steady (r : Res V) (must : Bool) :=
  match r with
  | .ok (.bool b) => b || !must
  | _ => false

def silent (r : Res (List V)) :=
  match r with | .ok [] => true | _ => false

private def state := mkConst ``V
private def v := mkBVar 0
private def wrap (e : Expr) := mkLambda `s .default state e
private def pair := mkApp2 (mkConst ``both)
private def every (xs : List Expr) := xs.foldr pair (mkConst ``true)

private def raw (p : Prog) (f : Nat) : TermElabM Expr := do
  let some a := p.acts[f]? | throwError "missing action"
  return action ⟨p, budget - 1, [v], []⟩ a

private def test (p : Prog) (us : List V) (e : Core) :=
  expr ⟨p, budget, v :: us.map toExpr, []⟩ e

/-- Substitute a function body in a definition, keeping the remainder
verbatim. This keeps the error handling of Program.look in one place. -/
private def substitute (fn : Name) (subs : List (Name × Expr)) : TermElabM Expr := do
  let some body := (← getConstInfo fn).value? | throwError "missing definition {fn}"
  return body.replace fun e => if e.isConst then subs.lookup e.constName! else none

private def forProgram (e : Expr) := mkLambda `p .default (mkConst ``Program) (wrap e)

def constraint (x : Res V) (rest : Res Bool) : Res Bool :=
  let result : Res Bool := match x with
    | .ok (.bool b) => .ok b
    | .ok _ => .gap (.frame "constraint value")
    | .fault => .fault
    | .gap g => .gap g
  match result with
  | .ok true => rest
  | r => r

private def admission (c : Context) : TermElabM Expr := do
  let p := c.base.prog
  let tests ← c.filters.mapM fun k => do
    let some a := p.funcs[k.pred]? | throwError "missing state constraint"
    pure (expr ⟨p, budget-1, [v], []⟩ a)
  let result := tests.foldr (mkApp2 (mkConst ``constraint))
    (mkApp2 (mkConst ``Res.ok) (mkConst ``Bool) (mkConst ``true))
  let ks := mkApp (mkConst ``List [0]) (mkConst ``Constraint)
  return mkLambda `p .default (mkConst ``Program) (mkLambda `ks .default ks (wrap result))

private def stepFor (c : Context) (idle : Option Expr) : TermElabM Expr := do
  let p := c.base
  let mut parts := [(``Program.transition, forProgram (← raw p.prog p.next))]
  unless p.bounded do
    let ps ← p.invariants.mapM fun i => do
      let some a := p.prog.funcs[i]? | throwError "missing invariant"
      pure (mkApp (mkConst ``predOf) (expr ⟨p.prog, budget-1, [v], []⟩ a))
    parts := (``Program.slots, forProgram (← Meta.mkListLit (mkConst ``SourceSem.Pred) ps)) :: parts
  let look ← substitute ``Program.look parts
  let sound ← substitute ``Program.sound parts
  let lets ← substitute ``Context.lets [(``Program.admits, ← admission c)]
  let test ← substitute ``admitted [(``Context.lets, lets)]
  let out ← substitute ``outside [(``Context.lets, lets), (``Program.sound, sound)]
  let subject := mkConst `subject
  if let some quiet := idle then
    let inactive := mkLambda `f .default (mkConst ``Fairness) (wrap quiet)
    let land ← substitute ``Graded.land [(``outside, out), (``admitted, test)]
    let lands ← substitute ``Graded.lands [(``Graded.land, land)]
    let check ← substitute ``Graded.step [(``Program.look, look), (``admitted, test),
      (``Graded.lands, lands), (``LocalProgress.idle, inactive)]
    return mkApp check subject
  let land ← substitute ``FastC.land [(``outside, out), (``admitted, test)]
  let lands ← substitute ``FastC.lands [(``FastC.land, land)]
  let check ← substitute ``FairTable.step [(``Program.look, look), (``admitted, test), (``FastC.lands, lands)]
  return mkApp check (mkConst `plan)

private def clauses (f : Fairness) : TermElabM (List Expr) :=
  f.clauses.mapM fun k => do return mkApp2 (mkConst ``changing) v (← raw f.table k.act)

def twin (step : Test) (row : V → Bool) : Test := fun all s ns => step all s ns && row s

private def prepare (c : ConfinedContext) (cs : List Expr) (row : Expr)
    (idle : Option Expr := none) : TermElabM Expr := do
  let answered := every (cs.map (mkApp2 (mkConst ``isOk) (mkApp (mkConst ``List [0]) state)))
  let step ← stepFor c.context idle
  let join := if idle.isSome then ``Graded.joint else ``twin
  return mkApp2 (mkConst join) step (wrap (pair answered row))

elab "replies% " path:str model:str pos:num idx:num file:str : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some qs := Response.read g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported property"
  let .ok ks := fromJson? (α := List Nat) (← fileJson file.getString) | throwError "clause indices"
  unless ks.length == qs.length do throwError "wrong number of clauses"
  let cs ← clauses c.fairness
  let rs ← (qs.zip ks).mapM fun (q, k) => do
    let some changes := cs[k]? | throwError "missing clause"
    let ask := fun e => wrap (mkApp (mkConst ``answer) (test q.table q.values e))
    pure (mkApp4 (mkConst ``owes) (ask q.trigger) (ask q.goal) (wrap changes) v)
  prepare c cs (every rs)

elab "eventuallyAlways% " path:str model:str pos:num idx:num : term => do
  let g ← graphFile path.getString
  let .ok c := readQ g model.getString | throwError "unsupported model"
  let some q := Stabilization.read g model.getString c ⟨pos.getNat, idx.getNat⟩ | throwError "unsupported property"
  let cs ← clauses c.fairness
  let idle := every (cs.map (mkApp (mkConst ``silent)))
  let rs := q.values.map fun us => mkApp2 (mkConst ``steady) (test q.table us q.goal) idle
  prepare c cs (every rs) (some idle)

end F0.V11.Replay

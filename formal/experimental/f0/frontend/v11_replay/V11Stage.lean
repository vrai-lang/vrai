import V11StabilizationQuote

/-! Partially evaluate a fixed Core program, leaving the state open.
The writer is untrusted. Equality with the ordinary evaluator must
hold by kernel conversion, before the first state is checked. -/

namespace F0.V11.Replay
open SourceSem (Res)

def consArg (r : Res V) (rs : Res (List V)) : Res (List V) :=
  match r with
  | .ok v => match rs with
    | .ok vs => .ok (v :: vs)
    | .fault => .fault
    | .gap g => .gap g
  | .fault => .fault
  | .gap g => .gap g

def pack (i : Nat) (xs : Res (List V)) := xs.bind fun vs => .ok (.con i vs : V)
def seqOf (xs : Res (List V)) := xs.bind fun vs => .ok (V.list vs)
def operation (o : Op) (xs : Res (List V)) := xs.bind (apply o)
def cond (x y z : Res V) := onBool x (fun _ => y) (fun _ => z) .fault .gap
def over (a : Bool) (d : Res V) (f : V → Res V) := (elements d).bind (quant a f)
def pick (d : Res V) (f : V → Res V) := (elements d).bind (first f)
def collect (d : Res V) (f : V → Res V) :=
  (elements d).bind fun vs => (gather f vs).bind fun xs => .ok (V.list xs)
def storeValue (ds : Defs) (t : Ty) (r : Res V) :=
  r.bind fun v => (natural ds typeDepth t v).bind fun _ => .ok v

def out (r : Res V) := Run.after r fun v => .done [v] false
def branch (r : Res V) (a b : Run) := onBool r (fun _ => a) (fun _ => b) (.done [] true) .gap
def anyOf (r : Res V) (f : V → Run) := Run.after (elements r) (runs f)
def bindRun (r : Run) (k : V → Run) : Run :=
  match r with
  | .gap g => .gap g
  | .done ws f => Run.join (.done [] f) (runs k ws)

open Lean Elab
open Lean.Elab.Term hiding mkConst

private def val := mkConst ``V
private def vs := mkApp (mkConst ``List [0]) val
private def nil := mkApp (mkConst ``List.nil [0]) val
private def cons := mkApp (mkConst ``List.cons [0]) val
private def ok := mkApp (mkConst ``Res.ok) val
private def oks := mkApp (mkConst ``Res.ok) vs
private def done := mkApp2 (mkConst ``Run.done) nil (mkConst ``false)

private def lam (body : Expr) := mkLambda `v .default val body
private def push (env : List Expr) := mkBVar 0 :: env.map (·.liftLooseBVars 0 1)
private def argsOf (es : List Expr) := es.foldr (mkApp2 cons) nil
private def bindArgs (es : List Expr) : Expr :=
  es.foldr (fun x xs =>
    if x.isAppOf ``Res.ok && xs.isAppOf ``Res.ok then
      mkApp oks (mkApp2 cons x.appArg! xs.appArg!)
    else mkApp2 (mkConst ``consArg) x xs) (mkApp oks nil)

/-- Specialize through statically known calls. Recursive calls stay interpreted. -/
structure Scope where
  prog : Prog
  fuel : Nat
  env : List Expr
  visiting : List (Bool × Nat) := []

private def Scope.fallback (s : Scope) (op e : Expr) : Expr :=
  mkApp4 op (toExpr s.prog) (mkRawNatLit s.fuel) (argsOf s.env) e

private def Scope.callee (s : Scope) (action : Bool) (f : Nat) (xs : List Expr) : Option Scope := do
  guard (!s.visiting.contains (action, f) && xs.all (·.isAppOf ``Res.ok))
  return { s with env := xs.reverse.map (·.appArg!), visiting := (action, f) :: s.visiting }

partial def expr (s : Scope) (e : Core) : Expr :=
  let fallback := fun _ : Unit => s.fallback (mkConst ``eval) (toExpr e)
  let u := { s with fuel := s.fuel - 1 }
  let ev := expr u
  let body := fun b => lam (expr { u with env := push u.env } b)
  match e with
  | .lit v => mkApp ok (toExpr v)
  | .var i => match s.env[i]? with
    | some v => mkApp ok v
    | none => fallback ()
  | .op o es => mkApp2 (mkConst ``operation) (toExpr o) (bindArgs (es.map ev))
  | .con i es => mkApp2 (mkConst ``pack) (mkRawNatLit i) (bindArgs (es.map ev))
  | .list es => mkApp (mkConst ``seqOf) (bindArgs (es.map ev))
  | .ite c a b => mkApp3 (mkConst ``cond) (ev c) (ev a) (ev b)
  | .let_ a b => mkApp4 (mkConst ``Res.bind) val val (ev a) (body b)
  | .call f es =>
    match u.callee false f (es.map ev), s.prog.funcs[f]? with
    | some v, some b => expr v b
    | _, _ => fallback ()
  | .all d b => mkApp3 (mkConst ``over) (toExpr true) (ev d) (body b)
  | .exists_ d b => mkApp3 (mkConst ``over) (toExpr false) (ev d) (body b)
  | .choose d b => mkApp2 (mkConst ``pick) (ev d) (body b)
  | .collect d b => mkApp2 (mkConst ``collect) (ev d) (body b)
  | .store t x => mkApp3 (mkConst ``storeValue) (toExpr s.prog.defs) (toExpr t) (ev x)
  | _ => fallback ()

partial def action (s : Scope) (a : Act) : Expr :=
  let u := { s with fuel := s.fuel - 1 }
  let ev := expr u
  let rn := action u
  let body := fun b => lam (action { u with env := push u.env } b)
  let fallback := fun _ : Unit => s.fallback (mkConst ``run) (toExpr a)
  match a with
  | .ret e => mkApp (mkConst ``out) (ev e)
  | .require c t => mkApp3 (mkConst ``branch) (ev c) (rn t) done
  | .let_ e b => mkApp3 (mkConst ``Run.after) val (ev e) (body b)
  | .ite c t e => mkApp3 (mkConst ``branch) (ev c) (rn t) (rn e)
  | .any (.lit (.list xs)) b =>
    xs.foldr (fun x r => mkApp2 (mkConst ``Run.join)
      (action { u with env := toExpr x :: u.env } b) r) done
  | .any d b => mkApp2 (mkConst ``anyOf) (ev d) (body b)
  | .arms as => as.foldr (fun x r => mkApp2 (mkConst ``Run.join) (rn x) r) done
  | .call f es =>
    match u.callee true f (es.map ev), s.prog.acts[f]? with
    | some v, some b => action v b
    | _, _ => fallback ()
  | .bind x b => mkApp2 (mkConst ``bindRun) (rn x) (body b)
  | _ => fallback ()

end F0.V11.Replay

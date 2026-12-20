import InstanceScheduleNotes
import FamilyChoices

/- A caller reads the declaration and cached type through the production
lookup. The resolution is indexed by the path, the type by the expression. -/
namespace F0029.Instance.Ref
open _root_.Surface _root_.Surface.Check Family.Decl
open Family.Decl.Replay (ok_bind)
set_option maxHeartbeats 300000
set_option Elab.async false

structure Use where
  name : Ident
  path : Span
  pos : Span

def Use.expr (x : Use) := localExpr x.name x.path x.pos

def Use.write (x : Use) (t : Ty) : Schedule.Write :=
  ⟨x.pos,t,some (x.path,.const x.name.text)⟩

structure Bound (s : St) (env : Env) (x : Use) (t : Ty) : Prop where
  free : env.findSome? (fun scope => scope.lookup x.name.text) = none
  hit : s.consts.contains x.name.text = true
  type : s.constTys.get? x.name.text = some t
  plain : (pathText ⟨[x.name],x.path⟩ == "None") = false

variable {s : St} {env : Env} {x : Use} {t : Ty}

theorem Bound.direct (a : Bound s env x t) (r : Root s) (l : Log) :
    (needsContext x.expr).run (atEnv s env l) = .ok (false,atEnv s env l) := by
  suffices ∀ d, (needsContextAt (d+1) x.expr).run (atEnv s env l) = .ok (false,atEnv s env l)
    from this 99999
  intro d
  rw [needsContextAt.eq_def]
  simp only [Use.expr,localExpr,Expr.k,a.plain,usedCtorPath,usedCtor,Check.lookup,
    StateT.run_bind,StateT.run_get,pure_bind,atEnv,putLog,r.cur,r.root,String.empty_append,
    a.hit,Bool.not_true,Bool.and_false]
  rfl

private theorem cached {st : St} {key : String} (d : Nat) (p : Span)
    (hit : st.constTys.get? key = some t) :
    (constTyAt (d+1) key p).run st = .ok (t,st) := by
  rw [constTyAt]
  dsimp only
  simp only [StateT.run_bind,StateT.run_get,pure_bind,hit]
  rfl

theorem Bound.path (a : Bound s env x t) (r : Root s) (l : Log) (d : Nat) (w : Option Ty) :
    (pathExprAt (d+2) ⟨[x.name],x.path⟩ w).run (atEnv s env l) =
      .ok ({ty := t},atEnv s env (uses l x.path (.const x.name.text))) := by
  rw [pathExprAt]
  dsimp only
  let st := atEnv s env l
  have miss : (Check.lookup x.name.text).run st = .ok (none,st) := by
    unfold Check.lookup
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only [st,atEnv]
    rw [a.free]
    rfl
  have path : (scopedPath ⟨[x.name],x.path⟩).run st = .ok ((0,[x.name]),st) := by
    simp [scopedPath,scopedPath.go,st,atEnv,putLog,r.cur]
    rfl
  have prefixOK : st.units[0]!.pre = "" := r.root
  have found : st.consts.contains x.name.text = true := a.hit
  unfold st at miss path prefixOK found
  rw [StateT.run_bind,miss,ok_bind]
  dsimp only
  rw [StateT.run_bind,path,ok_bind]
  dsimp only
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [prefixOK,String.empty_append,StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [found,ite_eq_left rfl,StateT.run_bind,note r,ok_bind]
  dsimp only
  rw [StateT.run_bind,cached d _ (show (atEnv s env (uses l x.path (.const x.name.text))).constTys.get?
    x.name.text = some t from a.type)]
  rfl

theorem Bound.body (a : Bound s env x t) (r : Root s) (l : Log) (d : Nat) (w : Option Ty) :
    (exprBodyAt (d+3) x.expr w).run (atEnv s env l) =
      .ok ({ty := t},atEnv s env (uses l x.path (.const x.name.text))) := by
  rw [exprBodyAt.eq_def]
  exact a.path r l d w

run_cmd Induction.audit ``Bound.direct
run_cmd Induction.audit ``Bound.body
end F0029.Instance.Ref

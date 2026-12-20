import FamilyBinders

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def Log.ensure (l : Log) (id : Nat) :=
  if l.monoDone.contains id then l else {l with monoDone := id :: l.monoDone}

theorem mono {s : St} (none : s.monoOrigin = {}) (env : Env) (l : Log) (d id : Nat) :
    (ensureMonoAt (d+1) id).run (atEnv s env l) =
      .ok ((),atEnv s env (l.ensure id)) := by
  rw [ensureMonoAt]
  cases eq : l.monoDone.contains id <;>
    simp only [atEnv,putLog,Log.ensure,StateT.run_bind,StateT.run_get,pure_bind,eq,Bool.false_eq_true,↓reduceIte] <;>
      simp [none] <;> rfl

def methodName (owner : String) (m : Ident) := owner ++ "::" ++ m.text

def send (recv : Span) (m : Ident) (args : List Arg) (sp : Span) :=
  Expr.mk (.method (.mk .selfValue recv) m args) sp

def Log.sent (l : Log) (caller owner : String) (m : Ident) :=
  (uses l m.span (.fn (methodName owner m))).edge caller (methodName owner m) true

structure Active (s : St) (owner caller : String) (id : Nat) : Prop extends Root s where
  within : s.within = some caller
  hasSelf : s.body.hasSelf = true
  selfTy : s.body.selfTy = .def_ id
  origin : s.monoOrigin = {}
  layout : ∃ fields, s.types[id]? = some ⟨owner,.struct fields⟩

theorem invoke {s env l u v owner caller id args ts vs}
    (a : Active s owner caller id) (recv : Span) (m : Ident) (sp : Span) (d : Nat)
    (receiver : Save s env l u (d+1) (.mk .selfValue recv) none (.def_ id))
    (hit : s.callables.get? (methodName owner m) = some (.action (.def_ id :: ts) (.def_ id)))
    (params : (callArgsAt (d+1) args ts (methodName owner m) sp).run (atEnv s env (u.ensure id)) =
      .ok (vs,atEnv s env v)) :
    (stepAt (d+3) (send recv m args sp) (.def_ id)).run (atEnv s env l) =
      .ok ((),atEnv s env (v.sent caller owner m)) := by
  have defKey : (defKey?At (d+1) (.def_ id)).run (atEnv s env u) =
      .ok (some owner,atEnv s env u) := by
    obtain ⟨fs,layout⟩ := a.layout
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp layout
    rw [defKey?At]
    simp [defOf,atEnv,putLog,getElem!_pos s.types id lt,eq]
    rfl
  let mid := atEnv s env (u.ensure id)
  have name : (methodKey owner m.text {ty := .def_ id}).run mid =
      .ok (methodName owner m,mid) := by
    simp [methodKey,StateT.run_bind,mid,atEnv,putLog,a.dispatch]
    rfl
  have call : (actionCallAt (d+2) (send recv m args sp)).run (atEnv s env l) =
      .ok (some ⟨methodName owner m,.def_ id :: ts,.def_ id⟩,
          atEnv s env (uses v m.span (.fn (methodName owner m)))) := by
    unfold Save at receiver
    rw [actionCallAt]
    dsimp only [send,Expr.k,Expr.sp]
    rw [StateT.run_bind,receiver,ok_bind,StateT.run_bind,defKey,ok_bind]
    dsimp only
    rw [StateT.run_bind,mono a.origin,ok_bind,StateT.run_bind,name,ok_bind,
      StateT.run_bind,StateT.run_get,pure_bind]
    have declared : mid.callables.get? (methodName owner m) =
        some (.action (.def_ id :: ts) (.def_ id)) := hit
    dsimp only
    rw [declared]
    simp [mid,StateT.run_bind,params,ok_bind,note a.toRoot]
    rfl
  rw [stepAt]
  dsimp only [send,Expr.k]
  unfold send at call
  rw [StateT.run_bind,call,ok_bind]
  have compat : compatible (.def_ id) (.def_ id) = true := by
    rw [compatible.eq_def,ite_eq_left (beq_self_eq_true _)]
  simp [StateT.run_bind,expectTy,compat,addStep,addRef,atEnv,putLog,a.within]
  rfl

run_cmd Induction.audit ``invoke

end F0029.Family.Decl

import FamilyLiteral

/- State reads, guarded steps, map updates and calls to Boolean helpers.
Only the helper rule adds a call edge here. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

def localValue {s k d t w p sp} {x : Ident} {env : Env} (r : Root s)
    (bound : env.findSome? (fun scope => scope.lookup x.text) = some (t,Check.Opaque.none))
    (want : w = none ∨ w = some t) :
    Eval s k env (d+4) (localExpr x p sp) w t where
  sites := [slot sp]
  calls := []
  summary := some (fun a => (a.use p (.local_ x.text)).save sp t)
  run := by
    intro l _ fresh
    refine ⟨_,local_read r x p sp d bound (fresh _ (.head _)) want,
      by simp only [notes_save,notes_use],?_,fun _ => by simp [saves,uses]⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    simp [saves,uses,Std.HashMap.getElem?_insert,Ne.symm hz]

def selectField {s : St} {k env d name ds id e sp w t} {x : Ident}
    (layout : s.types[id]? = some ⟨name,.struct ds⟩)
    (plain : s.plainFields = {})
    (found : (ds.find? (·.name == x.text)).map Check.Field.ty = some t)
    (base : Eval s k env d e none (.def_ id)) :
    Raw s k env d (.mk (.field e x) sp) w t :=
  base.map fun l u hit => by
    obtain ⟨f,hitF,rfl⟩ := Option.map_eq_some_iff.mp found
    have fs : (structFields (.def_ id)).run (atEnv s env u) =
        .ok (some (id,ds),atEnv s env u) := by
      simp only [structFields,StateT.run_bind,readDef layout,ok_bind]
      rfl
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    rw [StateT.run_bind,hit,ok_bind]
    dsimp only
    rw [StateT.run_bind,fs,ok_bind]
    dsimp only
    rw [hitF]
    dsimp only
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    have no : (atEnv s env u).plainFields.getD (id,x.text) .none = .none := by
      change s.plainFields.getD _ _ = _
      simp [plain]
    rw [no]; rfl

def index {s k env d a b e i sp w}
    (base : Eval s k env d e none (.map a b))
    (key : Eval s k env d i (some a) a) :
    Raw s k env d (.mk (.index e i) sp) w b :=
  base.pair key fun _ _ _ left right => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    rw [StateT.run_bind,left,ok_bind]
    dsimp only
    rw [StateT.run_bind,right]
    rfl

def guarded {s k env d c p e sp id}
    (guard : Eval s k ([]::env) d c (some .bool) .bool)
    (body : Step s k ([]::env) id (d+1) e) :
    Derivation s k env (stepBlockAt (d+2) (.mk [.require c p] e sp) (.def_ id)) :=
  unit <| guard.pair (ofUnit body) fun _ _ _ test step => by
    unfold Returns at *
    rw [stepBlockAt]
    dsimp only
    rw [scope_run,List.forIn_cons,StateT.run_bind,StateT.run_bind,StateT.run_bind,stepStmtAt.eq_def]
    dsimp only
    rw [StateT.run_bind]
    erw [test,ok_bind,step]
    rfl

def blockBranch {s k env d id b sp}
    (run : Derivation s k env (stepBlockAt d b (.def_ id))) :
    Derivation s k env (stepBranchAt (d+1) (.mk (.block b) sp) (.def_ id)) := by
  rw [stepBranchAt.eq_def]
  exact run

run_cmd Induction.audit ``guarded
run_cmd Induction.audit ``selectField

def update {s : St} {k env d a b e i v sp} {m : Ident}
    (static : s.staticOnly = false) (name : m.text = "update")
    (base : Eval s k env (d+1) e none (.map a b))
    (key : Eval s k env d i (some a) a)
    (value : Eval s k env d v (some b) b) :
    Raw s k env (d+2) (.mk (.method e m [.mk none i,.mk none v]) sp)
      (some (.map a b)) (.map a b) := by
  let args := [Arg.mk none i,Arg.mk none v]
  let pair : Evidence k (Returns s env (callArgsAt (d+1) args [a,b] "update" sp)
      [{ty := a},{ty := b}]) :=
    key.pair value fun l _ _ x y => by
      unfold Returns at *
      rw [callArgsAt]
      dsimp only [args]
      have pos : (positional [.mk none i,.mk none v]).run (atEnv s env l) =
          .ok ((),atEnv s env l) := rfl
      rw [StateT.run_bind,pos,ok_bind]
      simp [List.mapM_cons]
      erw [x,ok_bind,y]; rfl
  exact base.pair pair fun _ u _ recv hit => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [methodExprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,recv,ok_bind]
    dsimp only
    have no : (defKey?At (d+1) (.map a b)).run (atEnv s env u) =
        .ok (none,atEnv s env u) := by rw [defKey?At.eq_def]; rfl
    rw [StateT.run_bind,no,ok_bind]
    dsimp only
    simp only [isBv,isInt,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    rw [StateT.run_bind,StateT.run_get,pure_bind,
      show (atEnv s env u).staticOnly = false from static,ite_eq_right (by decide : ¬ false = true),name]
    dsimp only
    erw [StateT.run_bind,hit]
    rfl

run_cmd Induction.audit ``update

structure Member (s : St) (owner k : String) (id : Nat) : Prop extends Active s owner k id where
  owns : s.body.owner = some (.def_ id)
  dynamic : s.staticOnly = false
  plain : s.plainFields = {}
  returns : s.plainReturns = {}

theorem memberAt {s t ns id owner} {h : Header} {hs : List Header} (a : Typed ns s t) (b : Start owner ns id hs
      (hs.foldl (Methods.install ns id) t))
    (static : s.staticOnly = false) (mono : s.monoOrigin = {})
    (plain : s.plainFields = {}) (returns : s.plainReturns = {})
    (ordinary : lawCopy h.1 h.2 = false) (impl : h.1.isSome = true)
    (self : h.2.selfParam.isSome = true) :
    Member (enterBody ns id h (hs.foldl (Methods.install ns id) t)) owner.state (headerKey h) id := by
  refine ⟨active_entry b h _ rfl ordinary self ?_,?_,?_,?_,?_⟩
  · rw [Methods.frame,a.frame]; exact mono
  · change Pipeline.Surface.Tr.Fragment.receiver id h.1.isSome = _
    rw [impl]; rfl
  · rw [Methods.frame,a.frame]; exact static
  · rw [Methods.frame,a.frame]; exact plain
  · rw [Methods.frame,a.frame]; exact returns

def selfLiteral {s k env d id name ds fs base p sp ns} {x : Ident}
    (m : Member s name k id) (a : Scope ns s)
    (layout : s.types[id]? = some ⟨name,.struct ds⟩)
    (own : x.text = "Self")
    (fields : Evidence k (Writes s env d ds fs []))
    (finish : Evidence k (BaseOK s env d id ds fs base)) :
    Raw s k env (d+1) (stateExpr x p fs base sp) (some (.def_ id)) (.def_ id) :=
  literal m.toRoot a layout (by simp [own,m.owns]) fields finish

run_cmd Induction.audit ``memberAt

def helper {s id owner caller} {env : Env} {p m sp d w}
    (a : Member s owner caller id)
    (hit : s.callables.get? (methodName owner m) = some (.fn [.def_ id] .bool)) :
    Raw s caller env (d+4) (send p m [] sp) w .bool where
  sites := [slot p]
  calls := [methodName owner m]
  summary := some (fun a => (a.save p (.def_ id)).use m.span (.fn (methodName owner m)))
  run := by
    intro l _ free
    let u := saves s l p (.def_ id)
    let v := u.ensure id
    let mid := atEnv s env v
    let last := uses (v.edge caller (methodName owner m) false) m.span (.fn (methodName owner m))
    refine ⟨last,?_,by simp only [last,v,u,notes_use,notes_edge,notes_ensure,notes_save],?_,?_⟩
    · have recv := receive a.toActive env l p d (free _ (.head _))
      unfold Save at recv
      have defKey : (defKey?At (d+3) (.def_ id)).run (atEnv s env u) =
          .ok (some owner,atEnv s env u) := by
        obtain ⟨fs,layout⟩ := a.layout
        obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp layout
        rw [defKey?At]
        simp [defOf,atEnv,putLog,getElem!_pos s.types id lt,eq]
        rfl
      have name : (methodKey owner m.text {ty := .def_ id}).run mid =
          .ok (methodName owner m,mid) := by
        simp [methodKey,StateT.run_bind,mid,atEnv,putLog,a.dispatch]
        rfl
      unfold Returns
      rw [exprBodyAt.eq_def]
      dsimp only [send,Expr.k,Expr.sp]
      rw [methodExprAt.eq_def]
      dsimp only
      rw [StateT.run_bind,recv,ok_bind,StateT.run_bind,defKey,ok_bind]
      dsimp only
      rw [StateT.run_bind,mono a.origin,ok_bind,StateT.run_bind,name,ok_bind,
        StateT.run_bind,StateT.run_get,pure_bind]
      have decl : mid.callables.get? (methodName owner m) = some (.fn [.def_ id] .bool) := hit
      dsimp only
      rw [decl]
      dsimp only
      have args : (callArgsAt (d+3) [] [] (methodName owner m) sp).run mid = .ok ([],mid) := by
        rw [callArgsAt]; rfl
      have edge : (addRef (methodName owner m)).run mid =
          .ok ((),atEnv s env (v.edge caller (methodName owner m) false)) := by
        simp [addRef,mid,atEnv,putLog,a.within,StateT.run_bind]
        rfl
      simp only [List.head?_cons,List.tail_cons,beq_self_eq_true,↓reduceIte,StateT.run_bind,args,ok_bind,edge,
        note a.toRoot,StateT.run_get,pure_bind]
      simp [atEnv,putLog,a.returns]
      rfl
    · intro z hz
      change (u.ensure id).types.get? z = _
      rw [Log.ensures.1]
      simp only [List.mem_singleton] at hz
      simp [u,saves,Std.HashMap.getElem?_insert,Ne.symm hz]
    · intro z
      change (v.edge caller (methodName owner m) false).refs.getD z [] = _
      rw [edge_lookup]
      unfold v
      rw [Log.ensures.2]; rfl

run_cmd Induction.audit ``helper

end Replay
end F0029.Family.Decl

import FamilyVariables

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

structure Invocation where
  self : Span
  method : Ident
  x : Ident
  q : Span
  p : Span
  outer : Span

def Invocation.args (a : Invocation) : List _root_.Surface.Arg :=
  [.mk none (localExpr a.x a.q a.p)]

def Invocation.expr (a : Invocation) := send a.self a.method a.args a.outer

def invocation? : _root_.Surface.Expr → Option Invocation
  | .mk (.method (.mk .selfValue r) m [.mk none (.mk (.path ⟨[x],q⟩) p)]) z =>
    some ⟨r,m,x,q,p,z⟩
  | _ => none

structure ActionLookup (cx : Cx) (a : Invocation) (k : String) (f : _root_.Surface.FnItem)
    (id i : Nat) (S : TypedTLA.Ty) : Prop where
  method : cx.resAtRec cx.unit a.method.span = some (.fn k)
  defn : cx.st.fnDefs.get? k = some (f,0)
  kind : f.kind = .action
  signature : cx.st.callables.get? k = some (.action [.def_ id,.def_ i] (.def_ id))
  self : f.selfParam.isSome = true
  op : cx.st.fxOps.lookup k = none
  stack : cx.stack.contains k = false
  state : cx.lay (.def_ id) = .ok S
  carrier : cx.lay (.def_ i) = .ok .atom

def inside (cx : Cx) (k name v : String) : Cx :=
  {st := cx.st, unit := 0, key := k, fn := cx.freshScope k, self := some v,
   stack := k :: name :: cx.stack, recs := cx.recs, tempDepth := cx.tempDepth,
   consts := cx.consts, reserved := cx.live}

theorem invoke_action {cx a k f id i S} (lookup : ActionLookup cx a k f id i S)
    {Γ : TyEnv} {v} {Φ F} (alg : Alg Φ F) (out : Out Φ F) (d : Nat)
    (no : cx.wantAtRec cx.unit a.self = none) (recv : cx.self = some v)
    (var : Γ v = some S) {stmts tail sp} (body : f.body = .mk stmts tail sp) :
    trA (d+3) Φ Γ cx F alg out a.expr =
      bindParamsA (d+1) Φ Γ cx (inside cx k f.name.text v) F alg f.params
        [.def_ i] [.atom] a.args out stmts tail := by
  have hit : calledAction cx a.expr = some (k,some (.mk .selfValue a.self),a.args) := by
    simp only [calledAction,Invocation.expr,send,lookup.method,lookup.defn,lookup.kind]
    rfl
  have act : actionOf cx k = .ok (f,0,[.def_ id,.def_ i],.def_ id) := by
    simp only [actionOf,lookup.defn,lookup.signature]
    rfl
  rw [trA.eq_def]
  unfold Invocation.expr send at hit ⊢
  simp only [hit]
  rw [inlineA.eq_def]
  obtain ⟨r,has⟩ := Option.isSome_iff_exists.mp lookup.self
  simp only [act,Bind.bind,Except.bind,lookup.op,Option.isSome,lookup.stack,
    Bool.false_eq_true,↓reduceIte,List.mapM_cons,List.mapM_nil,lookup.state,lookup.carrier,
    pure,Except.pure,natDest,body,has]
  rw [self_ok Φ d no recv var]
  rfl

run_cmd Induction.audit ``invoke_action
theorem bind_actor {cx callee : Cx} {Γ : TyEnv} {v i} (a : Invocation)
    {Φ F} (alg : Alg Φ F) (out : Out Φ F) (d : Nat)
    (no : cx.wantAtRec cx.unit a.p = none)
    (res : cx.resAtRec cx.unit a.q = some (.local_ a.x.text))
    (loc : cx.locals.lookup a.x.text = some v) (var : Γ v = some .atom)
    (x : Ident) (te sp stmts tail) :
    bindParamsA (d+5) Φ Γ cx callee F alg [.mk x te sp] [.def_ i] [.atom] a.args out stmts tail =
      (do
        let b ← trBlockA (d+3) Φ (Γ.extend (callee.name x.text) .atom) (callee.bind x.text)
          F alg out stmts tail
        return alg.letAct (callee.name x.text) (variableAt var) b) := by
  rw [bindParamsA.eq_def]
  dsimp only [Invocation.args]
  rw [atom_arg Φ d no res loc var]
  simp only [bindParamsA.eq_def (d+4)]
  rfl

run_cmd Induction.audit ``bind_actor

end F0029.Family.Decl

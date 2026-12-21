import FamilyLogic

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def helperCx (cx : Cx) (k v : String) : Cx :=
  {st := cx.st, unit := 0, key := k, fn := cx.freshScope k, self := some v,
    stack := k :: cx.stack, recs := cx.recs, tempDepth := cx.tempDepth, consts := cx.consts}

variable {cx : Cx} {t : Check.St} {a : Notes} {Γ : TyEnv} {d : Nat}

theorem helper_term {k id S v p q e z} {m : Ident} {f : _root_.Surface.FnItem}
    {w : Tm .empty Γ .bool}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id)) (visible : t.opaqueTys.contains id = false)
    (self : cx.self = some v) (var : Γ v = some S)
    (res : a.res (slot m.span) = some (.fn k))
    (defn : t.fnDefs.get? k = some (f,0))
    (call : t.callables.get? k = some (.fn [.def_ id] .bool))
    (kind : (f.kind == .action) = false) (has : f.selfParam.isSome = true)
    (args : f.params = []) (body : f.body = .mk [] e z)
    (stack : cx.stack.contains k = false) (rec : cx.recs.lookup k = none)
    (lay : Front.lay t Front.layDepth (.def_ id) = some S)
    (inner : Term (helperCx cx k v) d e w) :
    Term cx (d+5) (send p m [] q) w := by
  have recv := self_term (Φ := .empty) (p := p) (d := d+2) r self var
  have base : cx.lay .bool = .ok .bool := by rfl
  have step : bindParams (d+2) .empty Γ cx (helperCx cx k v) [] [] [] [] f.body =
      .ok ⟨.bool,w⟩ := by
    rw [body,bindParams.eq_def]
    change trBlock (d+1) .empty Γ (helperCx cx k v) [] e = _
    rw [trBlock.eq_def]
    exact inner
  obtain ⟨param,h⟩ := Option.isSome_iff_exists.mp has
  have read := r.use res
  have checked := r.check ty
  unfold Term at recv ⊢
  unfold send
  rw [tr.eq_def]
  simp only [r.no]
  rw [trMethod.eq_def]
  simp only [_root_.Surface.Expr.sp,checked,Bind.bind,Except.bind,readsHandler,r.tables.opaqueEq,
    visible,Bool.false_eq_true,↓reduceIte,pure,Except.pure,recv,read]
  rw [inlineFn.eq_def]
  simp only [r.tables.definitions,defn,kind,r.tables.calls,call,Bool.false_eq_true,↓reduceIte,
    List.mapM_cons,List.mapM_nil,same_layout r.tables lay,base,Bind.bind,Except.bind,
    pure,Except.pure,h,r.unit,rec,stack,args,List.drop_succ_cons,List.drop_zero,
    natDest,Option.isSome,variableAt,bne_self_eq_false,Bool.and_false,Bool.false_and]
  change (do
    let a ← tryTranslation (bindParams (d+2) .empty Γ cx (helperCx cx k v) [] [] [] [] f.body) _ _
    pure a) = _
  rw [step]
  simp only [tryTranslation,body]
  split <;> rfl

run_cmd Induction.audit ``helper_term
end F0029.Family.Decl

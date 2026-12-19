import FamilyTerms

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

/-- Change only the recorded method resolution, keeping the method
declarations and all type and pattern annotations. -/
def reroute (s : Check.St) (m : Ident) (k : String) :=
  {s with resAt := s.resAt.insert (slot m.span) (.fn k)}

theorem rerouted {s t : Check.St} {a : Notes} (m : Ident) (k : String)
    (tables : TranslationState s t) (plain : Ordinary s) (book : entriesAt s = a) :
    TranslationState (reroute s m k) t ∧ Ordinary (reroute s m k) ∧
    entriesAt (reroute s m k) = a.use m.span (.fn k) := by
  refine ⟨⟨tables.types,tables.opaqueEq,tables.definitions,tables.calls,tables.ops,
    tables.derived,tables.effects⟩,
    ⟨plain.ty,plain.res,plain.pat,plain.want,plain.noWant,plain.bases⟩,?_⟩
  subst a
  simp [entriesAt,reroute,Notes.use,writeAt,funext_iff,Std.HashMap.getElem?_insert]

theorem use_here (a : Notes) (p : Span) (v : Check.Res) :
    (a.use p v).res (slot p) = some v := by simp [Notes.use,writeAt]

/-- On a miss, calledAction falls through to expression translation.
Prove that path fails too, including the receiver and inlineFn checks. -/
theorem method_missing {cx : Cx} {t a} (r : Recorded cx t a)
    {Γ : TyEnv} {v S id} {Φ F} (alg : Alg Φ F) (out : Out Φ F)
    (d : Nat) (call : Invocation) (k : String)
    (res : a.res (slot call.method.span) = some (.fn k))
    (missing : t.fnDefs.get? k = none)
    (ty : a.ty (slot call.self) = some (.def_ id))
    (clear : t.opaqueTys.contains id = false)
    (recv : cx.self = some v) (var : Γ v = some S) :
    trA (d+4) Φ Γ cx F alg out call.expr = .error s!"translator: no function {k}" := by
  have absent : cx.st.fnDefs.get? k = none := by rw [r.tables.definitions,missing]
  have miss : calledAction cx call.expr = none := by
    simp only [calledAction,Invocation.expr,send,r.use res,absent]
    rfl
  have sel := self_ok Φ d (r.no call.self) recv var
  unfold Invocation.expr send at miss ⊢
  rw [trA.eq_def]
  simp only [miss]
  rw [tr.eq_def]
  simp only [r.no]
  rw [trMethod.eq_def]
  simp only [_root_.Surface.Expr.sp,r.check ty,Bind.bind,Except.bind,readsHandler,
    r.tables.opaqueEq,clear,Bool.false_eq_true,↓reduceIte,pure,Except.pure,sel,r.use res]
  rw [inlineFn.eq_def]
  simp only [absent]
  rfl

run_cmd Induction.audit ``method_missing
end F0029.Family.Decl

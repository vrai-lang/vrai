import ActionAssembly

namespace B1.V1.Actions
open Surface F0029 Receiver Strict SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {f : FnItem} {env : Lex.Env} {ctx : SourceSem.Ctx} {l : Machine.Layout}

-- Recover the environment at the impl from the lexical loop. The
-- scheduled helper prefix is reversed in the signature lookup table.
private abbrev Scan := Lex.Env × List Lex.Use
private abbrev Step := Item → Scan → Option (ForInStep Scan)

private theorem before {fs : List FnItem} {tail : List Item}
    {acc final : Scan} {step : Step}
    (run : forIn (fs.map Item.fn ++ tail) acc step = some final)
    (one : ∀ f s r, step (.fn f) s = some r →
      ∃ σ refs, signature f = some σ ∧ r = .yield
        ({s.1 with helpers := σ :: s.1.helpers},s.2 ++ refs)) :
    ∃ hs uses, fs.reverse.mapM signature = some hs ∧
      forIn tail ({acc.1 with helpers := hs ++ acc.1.helpers},uses) step = some final := by
  induction fs generalizing acc with
  | nil => exact ⟨[],_,rfl,run⟩
  | cons f fs ih =>
    rw [List.map_cons,List.cons_append,List.forIn_cons] at run
    obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨σ,refs,lex,rfl⟩ := one f acc r hit
    obtain ⟨hs,u,eq,last⟩ := ih (acc := ({acc.1 with helpers := σ :: acc.1.helpers},acc.2 ++ refs)) rest
    exact ⟨hs ++ [σ],u,by simp [List.mapM_append,eq,lex],by simpa using last⟩

private theorem methodLoop {fs : List FnItem} {uses out : List Lex.Use}
    {step : FnItem → List Lex.Use → Option (ForInStep (List Lex.Use))}
    (run : forIn fs uses step = some out)
    (one : ∀ f u r, step f u = some r → ∃ refs, Lex.method h env f = some refs ∧
      r = .yield (u ++ refs)) :
    ∀ f ∈ fs, ∃ refs, Lex.method h env f = some refs := by
  induction fs generalizing uses with
  | nil => simp
  | cons f fs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,hit,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨refs,lex,rfl⟩ := one f uses r hit
    exact List.forall_mem_cons.mpr ⟨⟨_,lex⟩,ih (uses := uses ++ refs) next⟩

private def tailItems (items : List Item) := items.filter (fun | .fn _ => false | _ => true)

private theorem after {items : List Item} {acc final : Scan} {step : Step}
    (run : forIn (tailItems items) acc step = some final)
    (existsImpl : impls items ≠ [])
    (one : ∀ x s r, step x s = some r → match x with
      | .fn _ => True
      | .impl _ => ∀ f ∈ h.methods, ∃ refs, Lex.method h s.1 f = some refs
      | _ => r = .yield s) :
    ∀ f ∈ h.methods, ∃ refs, Lex.method h acc.1 f = some refs := by
  induction items generalizing acc with
  | nil => contradiction
  | cons x xs ih =>
    cases x <;> simp only [tailItems,List.filter_cons,ite_true,Bool.false_eq_true,ite_false,
      List.forIn_cons] at run
    all_goals
      first
      | exact ih run existsImpl
      | obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
        have stepOK := one _ acc r hit
        first
        | exact stepOK
        | cases stepOK
          exact ih (acc := acc) rest existsImpl


private theorem columnsEq {fs : List FieldDecl} {bs}
    (hit : fs.mapM (fun f => do
      return Lex.Binder.mk f.name.text f.name.span (← Lex.column f.ty)) = some bs) :
    bs = (fs.map SetupProof.make).map Column.binder := by
  induction fs generalizing bs with
  | nil => simpa using hit.symm
  | cons f fs ih =>
    rw [List.mapM_cons] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,⟨_,col,rfl⟩,_,rest,rfl⟩ := hit
    simp [ih rest,SetupProof.make,Column.binder,Column.key,col]

def locals (h : Header) (recv : Bool) : Lex.Env :=
  {globalsEnv h (columns h.state) with receiver := recv}

theorem methods (formed : Formed g c h q) :
    ∀ f ∈ h.methods, ∃ refs, Lex.method h (locals h false) f = some refs := by
  obtain ⟨i,orig⟩ := originalOf formed
  have run := formed.lexical
  unfold Lex.resolveAll at run
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at run
  obtain ⟨bs,fields,_,_,_,_,_,loop,_⟩ := run
  obtain ⟨hs,u,signatureEq,rest⟩ := before (fs := globals h.items) loop (by
    intro f s r hit
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨⟨hs,refs⟩,hit,rfl⟩ := hit
    unfold Lex.helper at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,k,ret,vs,params,_,_,v,_,_,_,eq⟩ := hit
    cases eq
    change f.params.mapM Pass.formal = some vs at params
    exact ⟨_,_,by simp [signature,ret,params],rfl⟩)
  have checked := after (items := h.items) (h := h) rest (by rw [orig.impl]; simp) (by
    intro x s r hit
    cases x <;> first | trivial | cases hit; rfl | skip
    obtain ⟨more,lex,_⟩ := Option.bind_eq_some_iff.mp hit
    exact methodLoop lex (by
      intro f u r step
      obtain ⟨refs,eq,last⟩ := Option.bind_eq_some_iff.mp step
      cases last
      exact ⟨_,eq,rfl⟩))
  have fieldsEq : bs = (columns h.state).map Column.binder := columnsEq fields
  subst bs
  unfold locals globalsEnv
  rw [signatureEq]
  simpa [schedule] using checked


end B1.V1.Actions

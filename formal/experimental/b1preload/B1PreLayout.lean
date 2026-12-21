import B1RecordRun

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}

def ctx (fr : SourceSem.Frame) : SourceSem.Ctx := ⟨fr,[]⟩

-- These equations are about the input and source frame before evaluation.
-- In particular, the initializer is selected in original method order.
structure Selection (g : Graph) (c : _root_.Scope.Invocation) (h : Header)
    (fr : SourceSem.Frame) (u : Frame.Input) : Prop where
  selected : Frame.selectInput g c.model = some u
  owner : u.init.owner.text = h.state.name.text
  member : u.init.member.text = h.init
  state : fr.state = h.state
  methods : fr.methods = h.methods
  init : fr.methods.find? (·.name.text = u.init.member.text) = some fr.init
  constants : fr.consts = []

theorem schema (s : Formed g c h q) (room : Within q.cost)
    (state : fr.state = h.state) :
    Schema (columns h.state) (ctx fr) (base h.state) := by
  obtain ⟨i,decl⟩ := originalOf s
  have ds := (measuredFields s room).1
  have ne := decl.checked
  simp only [Bool.and_eq_true,and_assoc] at ne
  have nonempty := ne.2.2.1
  have unique := of_decide_eq_true (Bool.and_eq_true_iff.mp (namesOf s).fields).2
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,fun a m => ⟨(ds a m).lex,(ds a m).typed _⟩⟩
  · simpa [columns] using nonempty
  · rw [columns,List.map_map]
    exact unique
  · rw [ctx,state]; rfl
  · simp only [ctx,state,decls]
  · rw [columns,List.map_map]; rfl

structure Fixed (h : Header) (env : Lex.Env) : Prop where
  owner : env.record = h.state.name.text
  fields : env.fields = (columns h.state).map Column.binder
  empty : env.vars = []
  off : env.receiver = false

theorem layout (s : Formed g c h q) (room : Within q.cost)
    (state : fr.state = h.state) (a : Fixed h env) :
    Assembly.Layout (columns h.state) (ctx fr) (base h.state) env :=
  ⟨schema s room state,legal s,a.fields,a.owner⟩

private theorem fieldMap {fs : List FieldDecl} {bs}
    (hit : fs.mapM (fun d => do
      return Lex.Binder.mk d.name.text d.name.span (← Lex.column d.ty)) = some bs) :
    bs = (fs.map make).map Column.binder := by
  induction fs generalizing bs with
  | nil => simp_all
  | cons f fs ih =>
    rw [List.mapM_cons] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,⟨_,col,rfl⟩,_,tail,rfl⟩ := hit
    simp [ih tail,make,Column.binder,Column.key,col]

-- Visit every item. Extracting only selected methods would miss malformed
-- records in unused methods, which the independent reader still scans.
private theorem visits {xs : List α} {start final : β}
    {step : α → β → Option (ForInStep β)} {P : β → Prop} {Q : α → Prop}
    (run : forIn xs start step = some final) (initial : P start)
    (next : ∀ x b r, P b → step x b = some r → Q x ∧ ∃ t, r = .yield t ∧ P t) :
    ∀ x ∈ xs, Q x := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨head,t,rfl,ok⟩ := next _ _ _ initial hit
    exact List.forall_mem_cons.mpr ⟨head,ih rest ok⟩

theorem methodRead (s : Formed g c h q) (mem : f ∈ h.methods) :
    ∃ env refs, Fixed h env ∧ Lex.method (schedule h) env f = some refs := by
  obtain ⟨i,orig⟩ := originalOf s
  have impl : Item.impl i ∈ (schedule h).items := by
    have m : i ∈ impls h.items := by rw [orig.impl]; simp
    obtain ⟨it,hit,eq⟩ := List.mem_filterMap.mp m
    cases it <;> try contradiction
    cases eq
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hit,rfl⟩)
  have run := s.lexical
  unfold Lex.resolveAll at run
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at run
  obtain ⟨bs,fields,_,_,_,_,_,loop,_⟩ := run
  refine visits (P := fun (a : Lex.Env × List Lex.Use) => Fixed h a.1)
    (Q := fun it => match it with
      | .impl _ => ∃ env refs, Fixed h env ∧ Lex.method (schedule h) env f = some refs
      | _ => True)
    loop ⟨rfl,fieldMap fields,rfl,rfl⟩ ?_ _ impl
  intro it b r pre step
  cases it <;> first | cases step; exact ⟨trivial,_,rfl,pre⟩ | skip
  all_goals
    obtain ⟨a,work,eq⟩ := Option.bind_eq_some_iff.mp step
    first
    | obtain ⟨_,_⟩ := a
      cases eq
      exact ⟨trivial,_,rfl,pre.owner,pre.fields,pre.empty,pre.off⟩
    | cases eq
      have visits' := visits (P := fun _ => True)
        (Q := fun m => ∃ refs, Lex.method (schedule h) b.1 m = some refs) work trivial
      refine ⟨?_,_,rfl,pre⟩
      have all : ∀ k ∈ h.methods, ∃ refs, Lex.method (schedule h) b.1 k = some refs := by
        apply visits'
        intro m before out _ it
        obtain ⟨uses,lex,last⟩ := Option.bind_eq_some_iff.mp it
        cases last
        exact ⟨⟨_,lex⟩,_,rfl,trivial⟩
      obtain ⟨refs,hit⟩ := all f mem
      exact ⟨b.1,refs,pre,hit⟩

end B1.V1.PreLoad

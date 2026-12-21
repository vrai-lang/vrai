import ScalarStaging

namespace B1.V1.Strict
open Surface F0029.Machine
open F0029 hiding Term
open TypedTLA (ValEnv)
open SourceSem (Res)

structure Call where
  id : Ident
  path : Span
  head : Span
  span : Span
  fn : FnItem
  code : Machine.Function
  args : List Child
  result : Lex.Kind

def Call.expr (c : Call) : Expr :=
  .mk (.call (.mk (.path ⟨[c.id],c.path⟩) c.head) (c.args.map Child.input)) c.span

def Call.term (c : Call) := inlineCall (c.args.map Child.binding) c.code

-- Lookup and recursive translation obligations, independent of evaluation.
structure Selected (p : At) (r : ReaderAt) (c : Call) : Prop where
  ordinary : c.id.text ≠ "maps" ∧ c.id.text ≠ "Some"
  ctor : SourceSem.ctorCall? p.ctx [c.id] = none
  source : SourceSem.function? p.ctx c.id.text = some c.fn
  tag : r.layout.tagFor c.id.text = none
  machine : r.layout.functions.find? (·.key == c.id.text) = some c.code
  params : c.fn.params = c.args.map Child.param
  compiled : c.code.params = c.args.map Child.formal
  out : Lex.scalar c.fn.ret = some c.result
  expected : shapeOf c.result = some c.code.result
  ready : ∀ a ∈ c.args, Ready r a
  distinct : ∀ {us vs}, Parameters c.fn.params us vs → (keys vs).Nodup

variable {c : Call} {r : ReaderAt} {p : At} {ρ : ValEnv}

theorem Selected.read (h : Selected p r c) {want} (scalar : want ≠ some Shape.nat) :
    applyFn (visit r.fuel) r.layout r.receiver r.locals c.code (c.args.map Child.input) =
      some c.term ∧
    visit (r.fuel+1) r.layout r.receiver r.locals want c.expr = some c.term := by
  have eq := translate h.ready h.compiled
  refine ⟨eq,?_⟩
  rw [Call.expr,visit]
  simp only [beq_eq_false_iff_ne.mpr scalar,beq_eq_false_iff_ne.mpr h.ordinary.1,
    beq_eq_false_iff_ne.mpr h.ordinary.2,Bool.false_eq_true,ite_false,h.tag,h.machine]
  exact eq

private theorem unfold_call (h : Selected p r c) :
    SourceSem.eval (p.fuel+1) p.ctx p.env c.expr = (do
      let us ← p.actuals c.args
      let e ← SourceSem.bindParams p.ctx ⟨[],none,[]⟩ c.fn.params us
      SourceSem.narrow p.ctx c.fn.ret (← SourceSem.evalBlock p.fuel p.ctx e c.fn.body)) := by
  rw [Call.expr,SourceSem.eval]
  simp only [SourceSem.support,h.ctor,h.source,Option.isSome_some,ite_true]
  rfl

def entered (ρ : ValEnv) (vs : Values) := enter (stage ρ (saved vs)) vs

-- The body hypothesis sees only a successfully bound callee, without
-- a receiver, and the aligned machine environment after the two folds.
def Body (p : At) (ρ : ValEnv) (c : Call) (o : Observation) : Prop :=
  ∀ us vs, o = .values us vs → Parameters c.fn.params us vs →
    ∀ e, SourceSem.bindParams p.ctx ⟨[],none,[]⟩ c.fn.params us = .ok e →
      e.self = none → Aligned (vars vs) e (entered ρ vs) →
      Related c.result (SourceSem.evalBlock p.fuel p.ctx e c.fn.body)
        (c.code.body.evalIn p.depth p.calls (entered ρ vs))

theorem reached_fault (h : Selected p r c) (ev : children p ρ c.args = some .fault) :
    SourceSem.eval (p.fuel+1) p.ctx p.env c.expr = .fault ∧
    c.term.evalIn p.depth p.calls ρ = .err := by
  obtain ⟨source,mach⟩ := runs h.ready ev
  exact ⟨by rw [unfold_call h,source]; rfl,mach _⟩

private theorem returned {k u v t} (ty : Lex.scalar t = some k)
    (rel : Related k u v) (ctx) :
    Related k (u >>= SourceSem.narrow ctx t) v := by
  cases rel with
  | fault => exact .fault
  | ok same =>
    change Related k (SourceSem.narrow _ _ _) _
    rw [narrow ty same]
    exact .ok same

theorem compose (h : Selected p r c) {o} (ev : children p ρ c.args = some o)
    (body : Body p ρ c o) :
    Related c.result (SourceSem.eval (p.fuel+1) p.ctx p.env c.expr)
      (c.term.evalIn p.depth p.calls ρ) := by
  cases o with
  | fault =>
    obtain ⟨l,r⟩ := reached_fault h ev
    rw [l,r]; exact .fault
  | values us vs =>
    obtain ⟨src,params,names,mach⟩ := runs h.ready ev
    rw [← h.params] at params
    have nd := h.distinct params
    obtain ⟨e,bound,self,align⟩ := params.isolated nd p.ctx (stage ρ (saved vs))
    have out := body us vs rfl params e bound self align
    rw [unfold_call h,src,Call.term,inlineCall,mach,reveal_all (p := p) h.ready names nd,Term.evalIn]
    change Related _ (SourceSem.bindParams _ _ _ _ >>= _) _
    rw [bound]
    exact returned h.out out p.ctx

/-- One call step. Children and body get the predecessor source budget.
    Reading the argument costs one visit. Inlined binds and ascriptions
    spend no machine recursion depth. No premise requires success. -/
theorem call (h : Selected p r c) {want} (scalar : want ≠ some Shape.nat)
    {bs} (align : Aligned bs p.env ρ)
    (child : ∀ a ∈ c.args, ∀ xs, Aligned bs p.env (stage ρ xs) →
      Related a.kind (p.source a) (p.machine (stage ρ xs) a))
    (body : ∀ {us vs}, Parameters c.fn.params us vs →
      ∀ e, SourceSem.bindParams p.ctx ⟨[],none,[]⟩ c.fn.params us = .ok e →
        e.self = none → Aligned (vars vs) e (entered ρ vs) →
        Related c.result (SourceSem.evalBlock p.fuel p.ctx e c.fn.body)
          (c.code.body.evalIn p.depth p.calls (entered ρ vs))) :
    visit (r.fuel+1) r.layout r.receiver r.locals want c.expr = some c.term ∧
    Related c.result (SourceSem.eval (p.fuel+1) p.ctx p.env c.expr)
      (c.term.evalIn p.depth p.calls ρ) := by
  obtain ⟨_,ev⟩ := children_of_ih align child
  exact ⟨(h.read scalar).2,compose h ev (fun _ _ _ params => body params)⟩

theorem no_gap {k g v} : ¬Related k (.gap g) v := by intro h; cases h

end B1.V1.Strict

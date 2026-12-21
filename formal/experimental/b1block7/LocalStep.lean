import ScalarEmission

namespace B1.V1
open Surface F0029 Strict

theorem HasType.seed {k ty} (h : HasType k ty) :
    ∃ u v t, Same k u v ∧ shapeOf k = some t := by
  cases h <;> first | exact ⟨_,_,_,.int 0,rfl⟩ | exact ⟨_,_,_,.flag false,rfl⟩

namespace Receiver
variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {pre : List Pass.Entry} {bs : Lex.Names} {b : Lex.Binder}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {σ : State cs}

-- Shadowing changes the visible local type and hint, never the helper tables.
theorem Prefix.under (lib : Prefix ctx l env table pre) (b : Lex.Binder) (hint) :
    Prefix ctx (push l b.name hint) {env with vars := b :: env.vars} table pre := by
  obtain ⟨g,c,h,q,vs,xs,rest,base,top,src,bound,ready,eq,built,fns,sigs,prices,all⟩ := lib
  exact ⟨g,c,h,q,vs,xs,rest,base,top,src,bound,ready,eq,built,fns,sigs,prices,all⟩

theorem Rel.scope (h : Rel cs bs ctx l s ρ σ) : ∃ Γ, Scope cs bs Γ := by
  refine ⟨Machine.Context.extend (fun x => (Lex.lookup bs x).bind (fun y => shapeOf y.kind))
    "self" (packed cs),?_,by simp [Machine.Context.extend]⟩
  intro x y hit
  have ne := (B0.legal (Bool.and_eq_true_iff.mp (h.locals.values hit).1).1).2.1
  simpa [Machine.Context.extend,ne] using (InScope.lexical bs hit)

-- No relation between the initializer and the dummy values is required.
-- Use this only to construct static suffix evidence, including after faults.
theorem Rel.seed {ty hint} (h : Rel cs bs ctx l s ρ σ)
    (step : Lex.extend bs b = some (b :: bs))
    (known : HasType b.kind ty) (safe : Hint b.kind hint) :
    ∃ u v, Rel cs (b :: bs) ctx (push l b.name hint)
      (s.bind b.name u ty) (ρ.extend b.name v) σ := by
  obtain ⟨_,scope⟩ := h.scope
  obtain ⟨u,v,_,same,shape⟩ := known.seed
  exact ⟨u,v,(extend h scope step same known safe shape).1⟩

theorem Rel.enter {ty hint u v} (h : Rel cs bs ctx l s ρ σ)
    (step : Lex.extend bs b = some (b :: bs)) (same : Same b.kind u v)
    (known : HasType b.kind ty) (safe : Hint b.kind hint) (xs) :
    Rel cs (b :: bs) ctx (push l b.name hint)
      (s.bind b.name u ty) ((stage ρ xs).extend b.name v) σ := by
  obtain ⟨_,scope⟩ := h.scope
  obtain ⟨_,_,_,_,kind⟩ := known.seed
  exact (extend (h.staged xs) scope step same known safe kind).1

theorem Scope.under {Γ t} (scope : Scope cs bs Γ)
    (step : Lex.extend bs b = some (b :: bs)) (kind : shapeOf b.kind = some t) :
    Scope cs (b :: bs) (Machine.Context.extend Γ b.name t) := by
  unfold Lex.extend at step
  split at step
  · next ok =>
    have legal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have ne := Ne.symm (B0.legal (Bool.and_eq_true_iff.mp legal).1).2.1
    exact ⟨scope.locals.cons kind,by simp [Machine.Context.extend,ne,scope.self]⟩
  · contradiction

variable {mode : Mode}

theorem Runtime.seed {ty hint} (h : Runtime mode bs ctx l s ρ)
    (step : Lex.extend bs b = some (b :: bs))
    (known : HasType b.kind ty) (safe : Hint b.kind hint) :
    ∃ u v, Runtime mode (b :: bs) ctx (push l b.name hint)
      (s.bind b.name u ty) (ρ.extend b.name v) := by
  cases mode with
  | method _ =>
    obtain ⟨_,r⟩ := h
    obtain ⟨_,_,next⟩ := r.seed step known safe
    exact ⟨_,_,next.runtime⟩
  | free =>
    obtain ⟨_,_,_,same,_⟩ := known.seed
    exact ⟨_,_,h.locals.extend step same known safe,h.2⟩

theorem Runtime.enter {ty hint u v} (h : Runtime mode bs ctx l s ρ)
    (step : Lex.extend bs b = some (b :: bs)) (same : Same b.kind u v)
    (known : HasType b.kind ty) (safe : Hint b.kind hint) (xs) :
    Runtime mode (b :: bs) ctx (push l b.name hint)
      (s.bind b.name u ty) ((stage ρ xs).extend b.name v) := by
  cases mode with
  | method _ =>
    obtain ⟨_,r⟩ := h
    exact (r.enter step same known safe xs).runtime
  | free => exact ⟨(h.locals.staged xs).extend step same known safe,h.2⟩

theorem ContextOK.under {Γ t} (scope : ContextOK mode bs Γ)
    (step : Lex.extend bs b = some (b :: bs)) (kind : shapeOf b.kind = some t) :
    ContextOK mode (b :: bs) (Machine.Context.extend Γ b.name t) := by
  cases mode with
  | method _ => exact Scope.under scope step kind
  | free => exact InScope.cons scope kind

end Receiver

namespace Flat
variable {bs : Lex.Names} {k j : Lex.Kind} {a b : Expr} {x : Ident} {p q r u sp : Span}

-- The destination applies only to the body. The producer checks the
-- initializer at none and puts its scalar type in the raw context.
theorem Inline.letOne (rhs : Inline bs j a)
    (tail : Inline (⟨x.text,x.span,j⟩ :: bs) k b) :
    Inline bs k (Raw.binding x p q r a b u sp) := by
  obtain ⟨v,kind,_,first⟩ := rhs
  obtain ⟨w,eq,_,last⟩ := tail
  refine ⟨w,eq,rfl,?_⟩
  intro Γ scope
  obtain ⟨init⟩ := (first scope).2 none (.inl rfl)
  have nested := last (scope.cons kind)
  have rawScope : (Machine.Context.extend Γ x.text (Machine.ofScalar v)).raw =
      F0029.put Γ.raw x.text v := by
    funext y
    by_cases h : y = x.text <;> cases v <;>
      simp [Machine.Context.raw,Machine.Context.extend,F0029.put,h] <;> rfl
  refine ⟨rfl,?_⟩
  intro want fit
  obtain ⟨body⟩ := nested.2 want fit
  rw [rawScope] at body
  exact ⟨.bind x init body⟩

theorem Inline.unhinted (h : Inline bs k b) (ns ρ) :
    Raw.observeRaw ns false ρ b = Raw.observeRaw (fun _ => false) false ρ b := by
  obtain ⟨_,_,_,check,_⟩ := h.produce (InScope.lexical bs)
  exact check.unhinted rfl _ _ _

end Flat
end B1.V1

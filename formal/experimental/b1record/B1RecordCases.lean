import B1RecordScalar

namespace B1.V1.Assembly.Cases
open Surface F0029 Receiver Strict

structure Site where
  cs : Columns
  ctx : SourceSem.Ctx
  l : Machine.Layout
  env : Lex.Env
  init : Bool
  s : SourceSem.Env
  ρ : TypedTLA.ValEnv
  Γ : Machine.Context

def Ready (a : Site) :=
  Input a.cs a.ctx a.l a.env a.init a.s a.ρ ∧ Visible a.cs a.env a.Γ

def method (ctx : SourceSem.Ctx) (l : Machine.Layout) {cs} (σ : State cs) : Site :=
  ⟨cs,ctx,l,⟨l.owner,cs.map Column.binder,[],[],true⟩,false,
    initial ctx σ,ambient σ,Machine.Context.receiver (packed cs)⟩

theorem start {cs ctx l} (schema : Schema cs ctx l) (tags : l.tags = []) (constants : l.constants = [])
    (names : (cs.map Column.key).all B0.identifier = true)
    {σ : State cs} (align : Receiver.Matches σ) : Ready (method ctx l σ) := by
  have h := schema.start tags constants align
  exact ⟨⟨⟨schema,names,rfl,rfl⟩,rfl,h.locals,by simp [method],fun _ => ⟨σ,h⟩⟩,
    (Receiver.Scope.initial cs).locals,fun _ => rfl⟩

def bindInt (a : Site) (x : Ident) (z : Int) : Site :=
  {a with
    l := push a.l x.text none,
    env := {a.env with vars := ⟨x.text,x.span,.int⟩ :: a.env.vars},
    s := a.s.bind x.text (.int z) (some .int), ρ := a.ρ.extend x.text (.int z),
    Γ := a.Γ.extend x.text .int}

theorem entered {a : Site} (ok : Ready a) (recv : a.init = false) {x : Ident} {z : Int}
    (step : (Lex.extend a.env.vars ⟨x.text,x.span,.int⟩).isSome)
    (fresh : x.text ≠ "self") : Ready (bindInt a x z) := by
  obtain ⟨h,vis⟩ := ok
  obtain ⟨σ,rel⟩ := h.method recv
  let b : Lex.Binder := ⟨x.text,x.span,.int⟩
  have le : Lex.extend a.env.vars b = some (b :: a.env.vars) := by
    change (Lex.extend a.env.vars b).isSome at step
    unfold Lex.extend at *
    split <;> simp_all
  have locals := h.locals.extend le (.int z) .int (.inl rfl)
  have se : (bindInt a x z).ρ "self" = some (value σ) := by
    simp [bindInt,TypedTLA.ValEnv.extend,Ne.symm fresh,rel.target]
  have schema : Schema a.cs a.ctx (bindInt a x z).l :=
    ⟨h.schema.nonempty,h.schema.unique,h.schema.owner,h.schema.source,h.schema.fields,
     h.schema.columns,h.schema.outer,h.schema.typed⟩
  refine ⟨⟨⟨schema,h.names,h.fields,h.owner⟩,h.mode,locals,by simp [bindInt,recv],
    ?_⟩,?_,?_⟩
  · exact fun _ => ⟨σ,schema,locals,rel.same,rel.source,se⟩
  · exact vis.locals.cons (b := b) rfl
  · intro yes
    simpa [bindInt,Machine.Context.extend,fresh,Ne.symm fresh] using vis.self yes

def read (a : Site) (r : Literal) :=
  Machine.record a.l a.env.receiver (Flat.names a.env.vars) r.expr

def Verified (a : Site) (r : Literal) : Prop :=
  ∃ step, read a r = some step ∧ (Machine.check a.Γ (packed a.cs) step).isSome ∧
    Outcome a.cs a.ctx.frame.state.name.text (SourceSem.eval 128 a.ctx a.s r.expr)
      (step.run 0 a.ρ)

theorem applyRules {a : Site} {r : Literal} (ok : Ready a)
    (lex : (Lex.writes (Lex.resolve 32) a.env a.init r.expr).isSome)
    (cost : (measure [] 33 true false r.expr).any
      (fun q => decide (q.height ≤ 256 ∧ 2*q.expanded ≤ 128)))
    (children : a.init = false → ∀ x e, (x,some e) ∈ r.fs → Derives e) :
    Verified a r := by
  obtain ⟨_,lex⟩ := Option.isSome_iff_exists.mp lex
  cases m : measure [] 33 true false r.expr with
  | none => rw [m] at cost; contradiction
  | some q =>
    rw [m] at cost
    have budget : q.height ≤ 256 ∧ 2*q.expanded ≤ 128 := of_decide_eq_true cost
    obtain ⟨ts,p,run⟩ := agreement (r := r) ok.1 lex m budget.1
      (fun h => fromDerives (children h) h)
    obtain ⟨_,check⟩ := p.check ok.2
    exact ⟨_,p.read,by rw [check]; rfl,run 128 budget.2 0⟩

end B1.V1.Assembly.Cases

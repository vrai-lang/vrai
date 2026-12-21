import PassFinish

namespace B1.V1.Pass
open Surface F0029

-- A covered prefix followed by one caller. Keep the prior and final
-- lookups together with the term that runs for all parameter values.
def Chain (g : Graph) (c : Scope.Invocation) (h : Header) (q : Candidate)
    (ctx : SourceSem.Ctx) (base : Machine.Layout) (previous : List FnItem)
    (f : FnItem) (u : Leaf.Site) (sp : Span) (input : Frame.Input) :=
  Frame.selectInput g c.model = some input ∧ f.body = .mk [] u.expr sp ∧
  ∃ pre b l a prior qs t last,
    Source g c h q (pre ++ [b]) ∧ pre.map Entry.fn = previous ∧ b.fn = f ∧
    chargeHelpers previous [] = some b.table ∧ Prepared base l ctx pre b a u prior qs ∧
    Compiled l ctx b u t ∧ Compile base (pre ++ [b]) ∧
    Finished base (pre ++ [b]) (globals h.items) last ∧
    Listed ctx (pre ++ [b]) last b l (b.code t) ∧
    (∃ code, Listed ctx (pre ++ [b]) last a prior code ∧
      l.functions.find? (·.key == u.id.text) = some code) ∧
    (∃ more, q.reading.uses = pre.flatMap Entry.uses ++
      (⟨.helper,u.id.span,a.signature.1⟩ :: more)) ∧
    ∃ i state generated, Setup h.items input h.state i base state generated ∧
      Machine.resolveInline h.items input = remaining input i.items last state generated

theorem chain {g c h q ctx starts base previous f u sp input i state generated}
    (formed : Formed g c h q) (bound : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (selected : Frame.selectInput g c.model = some input)
    (setup : Setup h.items input h.state i base state generated)
    (clean : Clean base) (empty : base.functions = [])
    (cut : globals h.items = previous ++ [f])
    (leaves : ∀ decl ∈ previous, Leaf.Covered decl.body)
    (tail : f.body = .mk [] (Leaf.Site.expr u) sp)
    (slice : ∀ arg ∈ u.args, Flat.Slice (SourceSem.argValue arg)) :
    Chain g c h q ctx base previous f u sp input := by
  obtain ⟨_,pre,b,rest,l,a,prior,qs,s,old,eq,_,built,charges,p,refs⟩ :=
    atTail formed bound ready clean empty cut leaves tail slice
  have endOfList := s.original.trans cut
  rw [List.map_append,old,List.map_cons,eq] at endOfList
  have nil := (List.cons.inj (List.append_cancel_left endOfList)).2
  cases List.map_eq_nil_iff.mp nil
  have r := s.ordered.mem (a := b) (by simp)
  obtain ⟨t,compiled⟩ := p.compile r built.clean (by rw [eq]; exact tail)
  have assembled : Built base (pre ++ [b]) (push l (b.code t)) :=
    .add built (Leaf.resolved compiled.declaration) rfl
  have stepOK := assembled.compile
  obtain ⟨last,done,pass⟩ := production s setup clean empty stepOK
  cases assembled.unique done.built
  obtain ⟨caller,leaf⟩ := p.listed s ready done compiled
  exact ⟨selected,tail,pre,b,l,a,prior,qs,t,_,s,old,eq,charges,p,compiled,stepOK,done,
    caller,leaf,refs,i,state,generated,setup,pass⟩

-- Project the same function selected after reorder for every input.
-- No outcome is required to be successful. Related rules out fuel gaps
-- at this budget and relates a reached source fault precisely to err.
def Executes (ctx : SourceSem.Ctx) (f : FnItem) (k : Lex.Kind) (code : Machine.Function) :=
  ∀ {us vs}, Parameters f.params us vs → ∀ ρ depth δ,
    ∃ s, SourceSem.bindParams ctx ⟨[],none,[]⟩ f.params us = .ok s ∧
      Strict.Related k (SourceSem.evalBlock SourceSem.budget ctx s f.body)
        (code.body.evalIn depth δ (enter ρ vs))

theorem Chain.execution {g c h q ctx base previous f u sp input}
    (run : Chain g c h q ctx base previous f u sp input) :
    ∃ last code k, SourceSem.function? ctx f.name.text = some f ∧
      Lex.scalar f.ret = some k ∧
      first base (globals h.items) = .ok (last,[]) ∧
      reorder last (globals h.items) = .ok last.functions ∧
      last.functions.find? (·.key == f.name.text) = some code ∧
      Executes ctx f k code ∧
      ∃ i state generated, Setup h.items input h.state i base state generated ∧
        Machine.resolveInline h.items input = remaining input i.items last state generated := by
  obtain ⟨_,_,pre,b,l,a,prior,qs,t,last,s,_,rfl,_,p,built,_,done,hit,_,_,finish⟩ := run
  refine ⟨last,b.code t,b.kind,hit.original,(s.ordered.mem (a := b) (by simp)).ret,
    done.firstPass,done.ordered,hit.found,?_,finish⟩
  intro us vs args ρ depth δ
  exact built.run args ρ SourceSem.budget depth δ p.enclosing.2

end B1.V1.Pass

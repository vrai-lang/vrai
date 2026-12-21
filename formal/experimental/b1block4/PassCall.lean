import PassTail

namespace B1.V1.Pass
open Surface F0029 Strict

def Entry.result (b : Entry) := (shapeOf b.kind).getD .bool

def Entry.code (b : Entry) (t : Machine.Term) : Machine.Function :=
  ⟨b.key,formalHints b.params,b.result,t⟩

structure Read (l : Machine.Layout) (b : Entry) (u : Leaf.Site) (t : Machine.Term) : Prop where
  visit : Machine.expression (l.scope b.fn.params (formalHints b.params)) false
    (Flat.names b.params) (some b.result) u.expr = some t
  declaration : Machine.scopedValue l false b.fn = some (b.code t)
  evidence : Flat.Evidence b.params b.kind t

def RunBody (ctx : SourceSem.Ctx) (b : Entry) (t : Machine.Term)
    (us : List SourceSem.Val) (vs : Values) (ρ : TypedTLA.ValEnv)
    (fuel depth : Nat) (δ : Machine.Calls) :=
  ∃ s, SourceSem.bindParams ctx ⟨[],none,[]⟩ b.fn.params us = .ok s ∧
    Related b.kind (SourceSem.evalBlock fuel ctx s b.fn.body)
      (t.evalIn depth δ (enter ρ vs))

structure Compiled (l : Machine.Layout) (ctx : SourceSem.Ctx) (b : Entry)
    (u : Leaf.Site) (t : Machine.Term) : Prop extends Read l b u t where
  run : ∀ {us vs}, Parameters b.fn.params us vs → ∀ ρ fuel depth δ,
    2 * b.size.expanded + 12 ≤ fuel → RunBody ctx b t us vs ρ fuel depth δ

variable {b a : Entry} {base l prior : Machine.Layout} {ctx : SourceSem.Ctx}
  {pre : List Entry} {u : Leaf.Site} {sp : Span} {qs : List Size} {us vs}

private theorem Recorded.scoped {t} (r : Recorded b) (clean : Clean l)
    (args : Parameters b.fn.params us vs) (tail : b.fn.body = .mk [] u.expr sp)
    (read : Machine.expression (l.scope b.fn.params (formalHints b.params)) false
      (Flat.names b.params) (some b.result) u.expr = some t) :
    Machine.scopedValue l false b.fn = some (b.code t) := by
  have params := args.signature (checked_helper r.lexical args).1
    clean.tags clean.constants clean.ranges
  have names : b.params = vars vs := Option.some.inj (r.params.symm.trans args.formals)
  rw [← names] at params
  obtain ⟨shape,col⟩ := scalarColumn r.ret clean.ranges
  have ret : Machine.column l b.fn.ret = some b.result := col.trans shape
  have check := r.lexical
  unfold Lex.helper at check
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp check
  have legal := guard_ok.mp ok
  simp only [Bool.and_eq_true] at legal
  obtain ⟨⟨⟨⟨⟨fn,spec⟩,types⟩,self⟩,allowed⟩,_⟩ := legal
  have empty : Typed [] ⟨[],none,[]⟩ (fun _ => none) l :=
    Typed.empty clean.tags clean.constants
  have name := (empty.variable allowed).1
  have locals : (formalHints b.params).map Prod.fst = Flat.names b.params := by
    simp [formalHints,Flat.names]
  unfold Machine.scopedValue
  simp only [fn,types,spec,name,self,Bool.and_self,Bool.false_eq_true,ite_false,
    guard,ite_true,params,ret,tail,bind,Option.pure_def,Option.bind_some,locals]
  simp [Machine.localBindings,read,Entry.code,Entry.key]

-- No hypothesis about the outcome of a single actual. The extra two
-- ticks pay for entering the statement-free body and the call itself.
theorem Prepared.invoke (p : Prepared base l ctx pre b a u prior qs)
    (r : Recorded b) (clean : Clean l) (tail : b.fn.body = .mk [] u.expr sp)
    (args : Parameters b.fn.params us vs) (ρ fuel depth δ)
    (room : 2 * b.size.expanded + 12 ≤ fuel) :
    ∃ t, Read l b u t ∧ RunBody ctx b t us vs ρ fuel depth δ := by
  obtain ⟨n,rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel-2,by omega⟩
  have names : b.params = vars vs := Option.some.inj (r.params.symm.trans args.formals)
  obtain ⟨s,bind,_,typed⟩ := args.typed (checked_helper r.lexical args).1 ctx ρ
    clean.tags clean.constants
  rw [← names] at typed
  have aligned : (b.caller l ctx s (enter ρ vs) n depth δ).Aligned := typed
  have hint : Hint b.kind (some b.result) :=
    .inr (scalarColumn r.ret clean.ranges).1.symm
  obtain ⟨_,t,_,_,_,visit,proof,_,run⟩ := Leaf.call p.valid
    (p.link s (enter ρ vs) n depth δ) aligned p.use.actuals
    p.declaration.1 p.descent.reader (p.descent.evaluator n room) hint.safe.1
  refine ⟨t,⟨visit,r.scoped clean args tail visit,?_⟩,s,bind,?_⟩
  · rw [p.use.result]; exact proof
  · rw [p.use.result,tail,SourceSem.evalBlock,SourceSem.blockWith]
    exact run

-- A signature inhabitant selects a single term. Determinism of the real
-- reader identifies it for every other binding, including faulting runs.
theorem Prepared.compile (p : Prepared base l ctx pre b a u prior qs)
    (r : Recorded b) (clean : Clean l) (tail : b.fn.body = .mk [] u.expr sp) :
    ∃ t, Compiled l ctx b u t := by
  obtain ⟨_,_,args⟩ := parameterWitness r.params
  obtain ⟨t,read,_⟩ := p.invoke r clean tail args (fun _ => none)
    SourceSem.budget 0 (fun _ => none) p.enclosing.2
  refine ⟨t,read,?_⟩
  intro us vs params ρ fuel depth δ room
  obtain ⟨t',other,run⟩ := p.invoke r clean tail params ρ fuel depth δ room
  cases Option.some.inj (read.visit.symm.trans other.visit)
  exact run

end B1.V1.Pass

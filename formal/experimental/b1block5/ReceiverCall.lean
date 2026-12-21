import ReceiverEvidence

namespace B1.V1.Receiver
open Surface F0029 Strict

-- All lookups point to the same ordered declaration. The equality on
-- functions alone is compatible with two failures. Success follows from
-- compiling that declaration, without consulting the actual values.
structure Linked (a : Pass.Entry) (u : Leaf.Site) (ctx : SourceSem.Ctx)
    (env : Lex.Env) (table : Table) (prior l : Machine.Layout) : Prop where
  recorded : Pass.Recorded a
  leaf : Leaf.Covered a.fn.body
  clean : Pass.Clean prior
  height : a.size.height ≤ 256
  name : u.id.text = a.key
  ctor : SourceSem.ctorCall? ctx [u.id] = none
  source : SourceSem.function? ctx u.id.text = some a.fn
  lexical : env.helpers.find? (·.1.name == u.id.text) = some a.signature
  price : table.lookup u.id.text = some a.size
  entry : l.functions.find? (·.key == u.id.text) = Machine.resolveValue prior false a.fn

variable {mode : Mode} {ctx : SourceSem.Ctx} {l prior : Machine.Layout}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
    {env : Lex.Env} {table : Table} {a : Pass.Entry} {u : Leaf.Site}
    {v : Lex.Value} {q : Size} {n m d : Nat} {flat : Bool} {w : Option Machine.Shape}

private theorem returnType {t k} (ty : Lex.scalar t = some k) :
    HasType k (SourceSem.ofType ctx t) := by
  unfold Lex.scalar at ty
  split at ty
  · next hi =>
    cases ty
    unfold B0.namedType at hi
    split at hi <;> try contradiction
    rw [SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq hi]; exact .int
  · split at ty <;> try contradiction
    next hb =>
      cases ty
      unfold B0.namedType at hb
      split at hb <;> try contradiction
      rw [SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq hb]; exact .flag

private theorem Linked.split (link : Linked a u ctx env table prior l)
    (lex : Lex.resolve (n+1) env false u.expr = some v)
    (cost : measure table (m+1) false flat u.expr = some q) :
    ∃ vs qs, u.args.mapM (readArg env n) = some vs ∧
      u.args.mapM (priceArg table m flat) = some qs ∧
      vs.map Lex.Value.kind = a.params.map Lex.Binder.kind ∧
      v.kind = a.kind ∧ q = callSize a.size qs := by
  rw [Leaf.Site.expr,Lex.resolve] at lex
  simp only [link.lexical,bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
    guard_ok,Option.some.injEq] at lex
  rw [Leaf.Site.expr,measure] at cost
  simp only [link.price,bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at cost
  obtain ⟨vs,read,_,eq,rfl⟩ := lex
  obtain ⟨qs,prices,rfl⟩ := cost
  exact ⟨vs,qs,read,prices,eq_of_beq eq,rfl,rfl⟩

-- The declaration is read at its own budget. The caller pays for
-- evaluation of its children and the free body at each reached use.
private theorem callAt (link : Linked a u ctx env table prior l)
    (fields : mode.accepts env.fields env.receiver)
    (lex : Lex.resolve (n+1) env false u.expr = some v)
    (cost : measure table (m+1) false flat u.expr = some q)
    (parts : ∀ arg ∈ u.args, ReadAt mode ctx l env table n m flat (SourceSem.argValue arg))
    (h : Runtime mode env.vars ctx l s ρ) (read : q.height ≤ d+1) (nw : w ≠ some .nat) :
    ∃ f t, Machine.scopedValue prior false a.fn = some f ∧
      l.functions.find? (·.key == u.id.text) = some f ∧
      Machine.applyFn (Machine.visit d) l mode.recv (Flat.names env.vars) f u.args = some t ∧
      Machine.visit (d+1) l mode.recv (Flat.names env.vars) w u.expr = some t ∧
      Result mode env.vars ctx l s ρ u.expr v.kind q t := by
  obtain ⟨vs,qs,refs,prices,sorts,out,rfl⟩ := link.split lex cost
  have room (j) (ok : 2 * (callSize a.size qs).expanded ≤ j+1) :=
    call_room read (fuel := j+12) (by omega)
  obtain ⟨as,ps,es,names,hints,args⟩ := arguments (cost := callSize a.size qs) fields h
    link.recorded.params refs prices sorts parts (d := d) (by
      intro x mem
      have := (room (2 * (callSize a.size qs).expanded) (by omega)).2 x mem
      exact ⟨this.1,fun j ok => Nat.le_of_add_le_add_right ((room j ok).2 x mem).2⟩)
  have valid := link.recorded.valid link.leaf link.clean
  obtain ⟨_,ws,params⟩ := Pass.parameterWitness link.recorded.params
  have aligned := Option.some.inj (params.formals.symm.trans link.recorded.params)
  obtain ⟨_,code,_,decl,proof,_⟩ :=
    valid.compile params ctx ρ link.height (Nat.le_refl _) 0 (fun _ => none)
  let f : Machine.Function := ⟨a.key,formalHints (vars ws),(a.decl prior).result,code⟩
  let c : Call := ⟨u.id,u.path,u.head,u.span,a.fn,f,as,a.kind⟩
  have found : l.functions.find? (·.key == u.id.text) = some f :=
    link.entry.trans (Leaf.resolved decl)
  have selected (j depth δ) : Selected ⟨ctx,s,j,depth,δ⟩ ⟨d,l,mode.recv,Flat.names env.vars⟩ c :=
    ⟨by rw [show c.id = u.id from rfl,link.name]; exact link.recorded.ordinary,
     link.ctor,link.source,by simp [Machine.Layout.tagFor,h.locals.tags],found,ps,
     by change formalHints (vars ws) = _; rw [aligned,hints],link.recorded.ret,valid.shape,
     fun x mem => (args x mem).ready,fun p => valid.distinct p⟩
  have same : u.expr = c.expr := by rw [Leaf.Site.expr,es]; rfl
  obtain ⟨applyFn,visit⟩ := (selected 0 0 (fun _ => none)).read nw
  refine ⟨f,c.term,decl,found,?_,same.symm ▸ visit,?_⟩
  · rw [es]; exact applyFn
  rw [out]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j budget
    cases j with
    | zero =>
      change 2 * max (1 + _) _ ≤ 0 at budget
      omega
    | succ j =>
      simp only [Leaf.Site.expr,SourceSem.tyOf,link.ctor,link.source,Option.bind_some]
      exact returnType link.recorded.ret
  · intro j _
    simp only [Leaf.Site.expr,SourceSem.support,link.ctor,link.source,Option.isSome_some,ite_true]
  · exact .inr (by rw [Leaf.Site.expr,Machine.hint,found]; exact valid.shape.symm)
  · intro Γ scope Φ
    exact ⟨f.result,valid.shape,callEvidence (f := f) args h.locals (ps ▸ params)
      (valid.distinct params) (aligned.trans names) (aligned ▸ hints) valid.shape proof scope Φ⟩
  · intro xs fuel budget depth δ
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := by
      change 2 * max (1 + _) _ ≤ fuel at budget
      exact ⟨fuel-1,by omega⟩
    have bound : 2 * a.size.expanded ≤ j := by have := (room j budget).1; omega
    rw [same]
    apply (Strict.call (selected j depth δ) nw (h.locals.values.staged xs) ?_ ?_).2
    · intro x mem later _
      have eq : stage (stage ρ xs) later = stage ρ (xs ++ later) := by simp [stage,List.foldl_append]
      change Related _ _ (x.term.evalIn depth δ _)
      rw [eq]
      exact (args x mem).run _ j budget depth δ
    · intro us values actual e bind _ _
      obtain ⟨_,_,ok,decl',_,result⟩ := valid.compile actual ctx
        (stage (stage ρ xs) (saved values)) link.height (n := j) bound depth δ
      cases SourceSem.Res.ok.inj (bind.symm.trans ok)
      have eq := congrArg Machine.Function.body (Option.some.inj (decl.symm.trans decl'))
      cases eq
      exact result

-- One read before quantifying over states. The seed only inhabits the
-- input relation. It need not return successfully or be reachable.
structure Invocation (mode : Mode) (bs : Lex.Names) (ctx : SourceSem.Ctx)
    (prior l : Machine.Layout) (a : Pass.Entry) (u : Leaf.Site) (d : Nat)
    (w : Option Machine.Shape) (k : Lex.Kind) (q : Size) (t : Machine.Term) : Prop where
  application : ∃ f, Machine.scopedValue prior false a.fn = some f ∧
    l.functions.find? (·.key == u.id.text) = some f ∧
    Machine.applyFn (Machine.visit d) l mode.recv (Flat.names bs) f u.args = some t
  visit : Machine.visit (d+1) l mode.recv (Flat.names bs) w u.expr = some t
  infer : ∀ {Γ}, ContextOK mode bs Γ → ∀ Φ, ∃ shape, shapeOf k = some shape ∧
    ∃ ev : Machine.ValueIn Φ Γ t shape, Machine.inferIn Φ Γ t = some ⟨shape,ev⟩
  uniform : ∀ {s ρ}, Runtime mode bs ctx l s ρ →
    Result mode bs ctx l s ρ u.expr k q t

theorem invokeAt (link : Linked a u ctx env table prior l)
    (fields : mode.accepts env.fields env.receiver)
    (lex : Lex.resolve (n+1) env false u.expr = some v)
    (cost : measure table (m+1) false flat u.expr = some q)
    (parts : ∀ arg ∈ u.args, ReadAt mode ctx l env table n m flat (SourceSem.argValue arg))
    (seed : Runtime mode env.vars ctx l s ρ) (read : q.height ≤ d+1) (nw : w ≠ some .nat) :
    ∃ t, Invocation mode env.vars ctx prior l a u d w v.kind q t := by
  obtain ⟨f,t,decl,found,app,hit,one⟩ := callAt link fields lex cost parts seed read nw
  refine ⟨t,⟨f,decl,found,app⟩,hit,fun scope Φ => one.infer scope Φ,?_⟩
  intro s' ρ' h
  obtain ⟨_,_,_,_,_,hit',r⟩ := callAt link fields lex cost parts h read nw
  cases Option.some.inj (hit.symm.trans hit')
  exact r

-- Context-independent arguments are a special case.
theorem invoke (link : Linked a u ctx env table prior l)
    (fields : mode.accepts env.fields env.receiver)
    (lex : Lex.resolve (n+1) env false u.expr = some v)
    (cost : measure table (m+1) false flat u.expr = some q)
    (parts : ∀ arg ∈ u.args, Derives (SourceSem.argValue arg))
    (seed : Runtime mode env.vars ctx l s ρ) (read : q.height ≤ d+1) (nw : w ≠ some .nat) :
    ∃ t, Invocation mode env.vars ctx prior l a u d w v.kind q t := by
  exact invokeAt link fields lex cost (fun arg mem => @parts arg mem mode ctx l env table n m flat)
    seed read nw

end B1.V1.Receiver

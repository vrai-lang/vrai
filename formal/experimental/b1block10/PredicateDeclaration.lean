import ActionPair

namespace B1.V1.Methods
open Surface F0029 Receiver Strict SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {f : FnItem} {last : Machine.Layout} {xs : List Pass.Entry}
  {ms : List Machine.Function}

-- A declaration is independent of the number of times it is requested.
def written (h : Header) (f : FnItem) :=
  f.name.text != h.init && f.name.text != h.next

def entry (f : FnItem) (t : Machine.Term) : Machine.Function :=
  ⟨f.name.text,[],.bool,t⟩

structure Meaning (cs : Columns) (ctx : SourceSem.Ctx) (f : FnItem)
    (t : Machine.Term) : Prop where
  typed : Nonempty (Machine.Predicate (packed cs) t)
  run : ∀ σ : State cs, Receiver.Matches σ → ∀ depth δ,
    Related .flag (SourceSem.evalBlock SourceSem.budget ctx (initial ctx σ) f.body)
      (t.evalIn depth δ (ambient σ))

structure Direct (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (f : FnItem) (t : Machine.Term) : Prop where
  kind : f.kind = .fn
  recv : f.selfParam.map (·.mode) = some .move
  params : f.params = []
  direct : Machine.scopedValue l true f = some (entry f t)
  resolved : Machine.resolveValue l true f = some (entry f t)
  method : Nonempty (Machine.Method (packed cs) (entry f t))
  meaning : Meaning cs ctx f t

theorem declaration (s : Formed g c h q) (bound : Within q.cost)
    (mem : f ∈ h.methods) (pred : written h f = true)
    (clean : Pass.Clean (actionLayout last ms))
    (world : World (columns h.state) ctx (actionLayout last ms) (locals h true) (prices h) xs) :
    ∃ t, Direct (columns h.state) ctx (unscoped last ms) f t := by
  obtain ⟨_,lex⟩ := Actions.methods s f mem
  simp only [written,Bool.and_eq_true,bne_iff_ne] at pred
  unfold Lex.method at lex
  simp only [beq_eq_false_iff_ne.mpr pred.1,beq_eq_false_iff_ne.mpr pred.2,
    Bool.false_or,Bool.false_eq_true,ite_false,bind,Option.bind_eq_some_iff,Option.pure_def,
    guard_ok] at lex
  simp only [Bool.and_eq_true] at lex
  obtain ⟨_,⟨⟨⟨spec,types⟩,params⟩,allowed⟩,_,⟨kind,ret⟩,_,recv,v,read,_,flag,_⟩ := lex
  have k : f.kind = .fn := by cases h : f.kind <;> rw [h] at kind <;> first | rfl | contradiction
  have args := List.isEmpty_iff.mp params
  have self : f.selfParam.map (·.mode) = some .move := by
    generalize f.selfParam.map (·.mode) = x at recv ⊢
    cases x with
    | none => contradiction
    | some y => cases y <;> first | rfl | contradiction
  have col := (B0.bool_column (l := unscoped last ms) clean.ranges ret).1
  obtain ⟨z,fields,ranges,roots,fee,limits,hit⟩ := Actions.budget s bound mem
  obtain ⟨height,expanded⟩ := root_room limits hit
  rw [bodySize,k] at fee
  cases body : f.body with
  | mk ss tail sp =>
    rw [body] at read fee
    have parts : Locals.Children (.method (columns h.state)) ctx (prices h) xs 127 241 true ss tail :=
      fun _ _ _ _ lib => recursive lib
    obtain ⟨σ,good⟩ := world.schema.inhabited
    have start := (world.schema.start clean.tags clean.constants good).runtime
    obtain ⟨fuel,t,limit,ok⟩ := Locals.ordered (d := 256) world.lib parts
      world.fields start read fee (Nat.le.step height) (w := some .bool) (by decide)
    have name := (start.locals.variable allowed).1
    have direct : Machine.scopedValue (unscoped last ms) true f = some (entry f t) := by
      obtain ⟨after,ns,defs,u,steps,visit,eq⟩ := ok.code
      have binds := steps.actual
      change Machine.localBindings Machine.expression (actionLayout last ms) true [] ss =
        some (after,ns,defs) at binds
      change Machine.expression after true ns (some .bool) tail = some u at visit
      have ps : Machine.parameters (unscoped last ms) [] = some [] := rfl
      have valid : Machine.variableName (unscoped last ms) f.name.text = true := name
      rw [Machine.scopedValue,kind,types,spec,valid,recv,args,ps,col,body]
      change (do
        let (l,ys,ds) ← Machine.localBindings Machine.expression (actionLayout last ms) true [] ss
        let v ← Machine.expression l true ys (some .bool) tail
        return Machine.Function.mk f.name.text [] .bool (Locals.chain ds v)) = _
      rw [binds]
      simp only [bind,Option.bind_some,visit,Option.pure_def,entry,eq,Locals.chain]
    have resolved : Machine.resolveValue (unscoped last ms) true f = some (entry f t) := by
      rw [Machine.resolveValue,direct]
      rfl
    have flagEq : v.kind = .flag := by
      cases h : v.kind <;> rw [h] at flag <;> first | rfl | contradiction
    obtain ⟨shape,shapeEq,ev⟩ := ok.proof (Scope.initial _) Machine.Signatures.empty
    rw [flagEq] at shapeEq
    cases shapeEq
    refine ⟨t,k,self,args,direct,resolved,ev,ev,?_⟩
    intro σ good depth δ
    rw [body]
    have run := ok.run (world.schema.start clean.tags clean.constants good).runtime []
      511 (by unfold SourceSem.budget at expanded; omega) depth δ
    rw [flagEq] at run
    exact run

-- The actual methods already installed are arbitrary. Determinism of
-- the first pass ties the scalar prefix to the layout of BuiltPair.
def Available (h : Header) (ctx : SourceSem.Ctx) (last : Machine.Layout) : Prop :=
  ∀ ms f, f ∈ h.methods → written h f = true →
    ∃ t, Direct (columns h.state) ctx (unscoped last ms) f t

theorem available {starts u}
    (s : Formed g c h q) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (crossed : Crossed g c h ctx u)
    (done : Pass.Finished (base h.state) xs (globals h.items) last) :
    Available h ctx last := by
  obtain ⟨_,_,_,_,pass,_,_,all⟩ := Actions.production s bound load crossed.state crossed.aligned
  have eq := done.firstPass.symm.trans pass.firstPass
  cases eq
  intro ms f mem pred
  exact declaration s bound mem pred (all ms true).1 (all ms true).2

end B1.V1.Methods

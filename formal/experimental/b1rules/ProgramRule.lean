import ScalarReaders
import ProductionChecked

/- From a loaded source frame to the transition of the produced core
   model. The check reads only the frame that the requested source gives. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver SetupProof

variable {ctx : SourceSem.Ctx} {st : StructItem} {l : Machine.Layout}

private theorem named {n t} (ok : B0.namedType n t = true) :
    ∃ x p s, t = .mk (.path ⟨[⟨n,x⟩],p⟩ []) s := by
  unfold B0.namedType at ok
  split at ok <;> try contradiction
  exact ⟨_,_,_,by rw [← eq_of_beq ok]⟩

private theorem direct {t w} (hit : width t = some w) : ∃ k, SetupProof.Direct t k := by
  unfold width at hit
  split at hit
  · split at hit <;> try contradiction
    exact ⟨_,.range _ _ _ _ _ (by assumption)⟩
  · split at hit <;> try contradiction
    next ok =>
      unfold Lex.scalar at ok
      split at ok
      · next h => obtain ⟨_,_,_,rfl⟩ := named h; exact ⟨_,.int ..⟩
      · split at ok <;> try contradiction
        next h => obtain ⟨_,_,_,rfl⟩ := named h; exact ⟨_,.flag ..⟩

/-- Integer, bounded integer and Boolean fields, with distinct names. -/
def scalarFields (st : StructItem) : Bool :=
  !st.fields.isEmpty && decide (st.fields.map (·.name.text)).Nodup &&
    st.fields.all fun f => (width f.ty).isSome

theorem schema (state : ctx.frame.state = st) (ok : scalarFields st = true) :
    Schema (columns st) ctx (base st) := by
  simp only [scalarFields,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨ne,nd⟩,all⟩ := ok
  refine ⟨?_,?_,by rw [state]; rfl,by rw [state,decls],?_,rfl,rfl,fun c m => ?_⟩
  · simpa [columns] using ne
  · rw [columns,List.map_map]; exact of_decide_eq_true nd
  · rw [columns,List.map_map]; rfl
  · obtain ⟨f,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (all f mem)
    obtain ⟨k,d⟩ := direct hit
    have d : SetupProof.Direct (make f).decl.ty (make f).kind := by simpa [make,d.lex] using d
    exact ⟨d.lex,d.typed ctx⟩

def scope (st : StructItem) : Lex.Env :=
  ⟨st.name.text,(columns st).map Column.binder,[],[],true⟩

/-- The action methods other than the transition, in declaration order. -/
def actions (ctx : SourceSem.Ctx) : List FnItem :=
  ctx.frame.methods.filter fun f => f.kind == .action && f.selfParam.isSome &&
    f.name.text != ctx.frame.next.name.text

def admit (ctx : SourceSem.Ctx) : Option Nat := do
  let st := ctx.frame.state
  guard (scalarFields st && decide (ctx.frame.methods.map (·.name.text)).Nodup)
  let known ← helpers scalars (scope st) (actions ctx) []
  let n ← body scalars known.find (scope st) ctx.frame.next
  guard (decide (n < SourceSem.budget))
  return n

/-- What the producer's own block reader returns for the transition. -/
def compiled (ctx : SourceSem.Ctx) : Option Machine.Step := do
  let l := base ctx.frame.state
  let hs ← resolve l (actions ctx) []
  return (← Machine.runBlock l hs true l.owner ctx.frame.next).body

private theorem resolves {fs : List FnItem} (nd : (fs.map (·.name.text)).Nodup) {f} (mem : f ∈ fs)
    (kind : (f.kind == .action) = true) (self : f.selfParam.isSome = true) :
    fs.find? (fun g => decide (g.name.text = f.name.text ∧ (g.kind == .action) = true ∧
      g.selfParam.isSome = true)) = some f := by
  induction fs with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | later
    · simp [kind,self]
    · have ne : g.name.text ≠ f.name.text := fun h =>
        fresh (List.mem_map.mpr ⟨f,later,h.symm⟩)
      simp only [List.find?_cons,ne,false_and,decide_false]
      exact ih tail later

/-- Every admitted program translates, and its transition keeps candidates,
order, repetitions and fault in every state of the declared types. -/
theorem translated (hit : (admit ctx).isSome = true) :
    ∃ step, compiled ctx = some step ∧
      ∀ σ : State (columns ctx.frame.state), Receiver.Matches σ → ∀ depth,
        Agrees (columns ctx.frame.state) ctx
          (SourceSem.step ctx (record ctx.frame.state.name.text σ)) (step.run depth (ambient σ)) := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp hit
  simp only [admit,bind,Option.bind_eq_some_iff,guard_ok] at hit
  obtain ⟨_,both,known,first,n,last,_,room,_⟩ := hit
  obtain ⟨fields,nd⟩ := Bool.and_eq_true_iff.mp both
  have sch := schema (ctx := ctx) rfl fields
  have start : Schema (columns ctx.frame.state) ctx ((base ctx.frame.state).scope [] []) :=
    ⟨sch.nonempty,sch.unique,sch.owner,sch.source,sch.fields,sch.columns,sch.outer,sch.typed⟩
  have own : Own (columns ctx.frame.state) ctx ((base ctx.frame.state).scope [] [])
      (scope ctx.frame.state) := ⟨start,rfl,rfl,rfl⟩
  obtain ⟨hs,done,all⟩ := table (hs := []) scalarsReads ⟨own,own⟩ rfl rfl (by
    intro f mem
    obtain ⟨m,shape⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true] at shape
    exact resolves (of_decide_eq_true nd) m shape.1.1 shape.1.2)
    (by intro key n hit; cases hit) (fun _ _ => rfl) first
  obtain ⟨step,m⟩ := method scalarsReads all ⟨own,own⟩ rfl rfl last
  exact ⟨step,by simp only [compiled,done,m.read,bind,Option.bind_some]; rfl,
    m.agrees (of_decide_eq_true room) start rfl rfl⟩

/-- The same for the checked core model that the producer issues. -/
theorem produced {g name} (c : Machine.Checked g name) (hit : (admit ctx).isSome = true)
    (link : compiled ctx = some c.source.plan.next)
    (σ : State (columns ctx.frame.state)) (ok : Receiver.Matches σ) :
    Agrees (columns ctx.frame.state) ctx
      (SourceSem.step ctx (record ctx.frame.state.name.text σ))
      (c.model.evA (Pipeline.Model.env (value σ)) c.model.next) := by
  obtain ⟨step,eq,all⟩ := translated hit
  cases Option.some.inj (eq.symm.trans link)
  rw [c.successors]
  exact all σ ok _

/-- The producer issues a core model for this source model, and its
transition is the source transition in every state of the declared types. -/
def Translates (g : Graph) (m : String) : Prop :=
  ∃ ctx starts, SourceSem.load g m = .ready ctx starts ∧
    ∃ c, Machine.produce g m = some c ∧
      ∀ σ : State (columns ctx.frame.state), Receiver.Matches σ →
        Agrees (columns ctx.frame.state) ctx
          (SourceSem.step ctx (record ctx.frame.state.name.text σ))
          (c.model.evA (Pipeline.Model.env (value σ)) c.model.next)

/-- Everything that the B1 classifier admits, from admission alone. -/
theorem classified {g : Graph} {c : _root_.Scope.Invocation} {q : Candidate}
    (hit : classify g c = some q) : Translates g c.model := by
  obtain ⟨h,k,made,_,_,u,fr,σ,p,ts,d,_,e⟩ := Production.classified hit
  have state : fr.state = h.state := d.prep.source
  have step := e.step
  rw [← state] at step
  exact ⟨_,_,d.load.ready,k,made,step⟩

/-- One source transition has one core transition. A core model whose
candidates or fault differ in one state is not a translation. -/
theorem refused {cs : Columns} {σ : State cs} {src} {good other : Pipeline.Model}
    (agrees : Agrees cs ctx src (good.evA (Pipeline.Model.env (value σ)) good.next))
    (differs : good.evA (Pipeline.Model.env (value σ)) good.next ≠
      other.evA (Pipeline.Model.env (value σ)) other.next) :
    ¬ Agrees cs ctx src (other.evA (Pipeline.Model.env (value σ)) other.next) :=
  fun bad => differs (unique agrees bad)

/-- The same rules with the core reader, in every program the B1
classifier admits. Its earlier free functions are available to a scalar. -/
theorem withFunctions {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
    {starts u} (formed : Formed g c h q) (room : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts) (state : ctx.frame.state = h.state)
    (input : SetupProof.Aligned h u) {f : FnItem} {n : Nat}
    (hit : body (core (prices h)) (fun _ => none)
      (globalsEnv h (columns h.state)) f = some n) :
    ∃ last, ∀ ms hs, ∃ step, Method (columns h.state) ctx (unscoped last ms) hs n f step := by
  obtain ⟨_,_,last,_,_,_,_,world⟩ := Actions.production formed room load state input
  refine ⟨last,fun ms hs => ?_⟩
  obtain ⟨clean,w⟩ := world ms true
  exact method coreReads (by intro key n hit; cases hit) ⟨w,rfl⟩ clean.tags clean.constants hit

#print axioms withFunctions
#print axioms translated
#print axioms produced
#print axioms classified
#print axioms refused
end B1.V1.Actions.Rules

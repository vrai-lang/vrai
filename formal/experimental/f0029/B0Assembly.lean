import B0TypeOk

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

def stateType (q : Reading) := boolTuple q.program.fields.length
def writtenRefs (q : Reading) := q.program.requests.map Request.written

/-- Local translation obligations for the two actions and each
    referenced predicate. No assumptions about trModel or trFull. -/
structure Parts (q : Reading) (st : Check.St) where
  first : Surface.FnItem
  second : Surface.FnItem
  initial : Linked st q.source.initial first
  step : Linked st q.source.step second
  init : Tr.Ta .empty (fun _ => none) (stateType q)
  next : Tr.Ta .empty (Pipeline.Model.selfTy (stateType q)) (stateType q)
  pred : Reference → Tr.Tm .empty (Pipeline.Model.selfTy (stateType q)) .bool
  atInit : Tr.stepActOf st (stateType q) (first,0,q.source.initial.qualified)
    (fun _ => none) false = .ok init
  atStep : Tr.stepActOf st (stateType q) (second,0,q.source.step.qualified)
    (Pipeline.Model.selfTy (stateType q)) true = .ok next
  atPred : ∀ r ∈ writtenRefs q, Tr.statePred st (stateType q) r.ref.expr = .ok (pred r)

variable {g : Graph} {m : String} {q : Reading} {st : Check.St}

def Parts.model (b : Parts q st) : Tr.TModel :=
  ⟨{cfg := elabCfg, init := b.init.a, next := b.next.a, deadlock := false,
    invs := ((writtenRefs q).map b.pred).map (·.e)}, stateType q,
    ⟨b.init.ok,b.next.ok,Tr.mem_map_e _,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩

def Parts.full (b : Parts q st) : Tr.TFull :=
  { model := b.model, state := q.source.record.name.text,
    invNames := (writtenRefs q).map (·.member.text), inductiveInv := some [],
    stabs := [], props := [], propErrs := [], ignored := [], leads := [],
    constraintNames := [], stepConstraintNames := [], stepPropNames := [], terminalName := none }

theorem Parts.clean (b : Parts q st) : NoExtras b.full := by
  unfold NoExtras
  repeat first | constructor | rfl

structure Inputs (q : Reading) (st : Check.St) (b : Parts q st) : Prop where
  settings : SettingsOf q.source (writtenRefs q)
  entries : st.model.entries = q.source.model.entries
  behavior : Tr.behaviorOf st = .ok (actPair q.source b.first b.second)
  state : Tr.stateOf st = .ok (.def_ 0,stateType q)
  typeOk : Tr.typeOkOf st (.def_ 0) (stateType q) 0 = .ok none
  links : ∀ r ∈ references q, ∃ f ∈ q.source.methods.items, Linked st r f

theorem Recorded.inputs (a : Recorded g q st) (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) (b : Parts q st) : Inputs q st b := by
  obtain ⟨rs,decls,h⟩ := spec.1
  have config := ((declared decls).bindings h).written
  have index := a.index plain spec bound
  obtain ⟨c,origin,_⟩ := source_has_checked spec bound
  obtain ⟨i,n,hi,hn,eq⟩ := a.behavior index config origin.header.initialOwner
  have uniq {r f k} (x : Linked st r f) (y : Linked st r k) : f = k :=
    (Prod.mk.inj (Option.some.inj (x.fn.symm.trans y.fn))).1
  rw [uniq hi b.initial,uniq hn b.step] at eq
  exact ⟨config,a.selection.2,eq,a.stateOf spec bound,a.typeOk _,a.links index⟩

variable {b : Parts q st}

theorem Inputs.refs (h : Inputs q st b) :
    CertifiedRun.refs st "invariants" = (writtenRefs q).map (·.ref.expr) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := h.settings
  rw [CertifiedRun.refs,Tr.setting,Tr.entriesOf,Tr.entriesIn,h.entries,e]; rfl

theorem Inputs.link (h : Inputs q st b) (r) (mem : r ∈ writtenRefs q) :
    ∃ f, Linked st r f := by
  obtain ⟨f,_,link⟩ := h.links r (.tail _ (.tail _ mem))
  exact ⟨f,link⟩

theorem Inputs.names (h : Inputs q st b) :
    ((writtenRefs q).map (·.ref.expr)).mapM (Tr.refName st) =
      .ok ((writtenRefs q).map (·.member.text)) := by
  rw [List.mapM_map]
  apply map_ok
  intro r mem
  obtain ⟨f,link⟩ := h.link r mem
  simp only [Function.comp_apply,Tr.refName,link.refFn,← link.name]
  rfl

theorem Inputs.generated (h : Inputs q st b) :
    CertifiedRun.generated st = .ok [] := by
  simp only [CertifiedRun.generated,h.state,h.behavior,actPair,h.typeOk,Bind.bind,Except.bind]
  rfl

theorem Inputs.model (h : Inputs q st b) :
    Tr.trModel st = .ok b.model := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := h.settings
  have lookup := h.entries.trans e
  have preds : ((writtenRefs q).map (·.ref.expr)).mapM (Tr.statePred st (stateType q)) =
      .ok ((writtenRefs q).map b.pred) := by
    rw [List.mapM_map]; exact map_ok b.atPred
  have stateless : Tr.stateless st = false := by rw [Tr.stateless,lookup]; rfl
  have empty : Tr.setting st "assumptions" = none := by
    rw [Tr.setting,Tr.entriesOf,Tr.entriesIn,lookup]; rfl
  simp only [Tr.trModel,stateless,Bool.false_eq_true,↓reduceIte,h.state,h.behavior,actPair,
    empty,Option.map_none,Option.getD_none,List.mapM_nil,b.atInit,b.atStep,h.typeOk,
    Bind.bind,Except.bind,pure,Except.pure]
  have refs : ((Tr.setting st "invariants").map Tr.listOf).getD [] =
      (writtenRefs q).map (·.ref.expr) := h.refs
  rw [refs,preds]
  simp only [Tr.setting,Tr.entriesOf,Tr.entriesIn,lookup,Tr.deadlockOf,Tr.fairOf]
  rfl

theorem Inputs.translate (h : Inputs q st b) :
    Tr.trFull st = .ok b.full := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := h.settings
  have lookup := h.entries.trans e
  have stateless : Tr.stateless st = false := by rw [Tr.stateless,lookup]; rfl
  have refs : ((Tr.setting st "invariants").map Tr.listOf).getD [] =
      (writtenRefs q).map (·.ref.expr) := h.refs
  have typeOk : Tr.typeOkOf st (.def_ 0) b.model.S 0 = .ok none := h.typeOk
  simp only [Tr.trFull,h.model,stateless,Bool.false_eq_true,↓reduceIte,h.state,h.behavior,actPair,
    typeOk,refs,h.names,Bind.bind,Except.bind]
  simp only [Tr.propsOf,Tr.trRankings,Tr.ignoredOf,Tr.setting,Tr.entriesOf,Tr.entriesIn,lookup]
  rfl

theorem Recorded.accept (a : Recorded g q st) (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) (b : Parts q st) (run : Check.checkModel g m true = .ok st) :
    Front.run g m = .ok st ∧ Tr.trFull st = .ok b.full ∧ Tr.accept g m = .ok b.full := by
  have translated := (a.inputs plain spec bound b).translate
  have front : Front.run g m = .ok st := by rw [Front.run,run]; rfl
  obtain ⟨_,decls,_⟩ := spec.1
  exact ⟨front,translated,Tr.accept_iff.mpr ⟨_,st,by rw [(declared decls).files]; rfl,
    front,translated,Family.Decl.no_handles a.effects _ _⟩⟩

run_cmd Induction.audit ``Recorded.accept
#print axioms Recorded.accept

end F0029.B0

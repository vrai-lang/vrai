import B0Bindings

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

variable {g : Graph} {m : String} {q : Reading} {st : Check.St}

/-- The observations needed after bodies and model checking. The table
    equalities compare against the independently proved declaration pass. -/
structure Recorded (g : Graph) (q : Reading) (st : Check.St) : Prop where
  model : st.model = (tableState g q.source true).model
  definitions : st.fnDefs = (tableState g q.source true).fnDefs
  types : st.types = (tableState g q.source true).types
  units : st.typeUnits = (tableState g q.source true).typeUnits
  opaqueTypes : st.opaqueTys = (tableState g q.source true).opaqueTys
  state : st.stateTy = some (.def_ 0)
  effects : st.effects = []
  wants : st.wantAt.isEmpty = true
  paths : ∀ r ∈ references q, st.resAt.get? (0,r.path.lo,r.path.hi) = some (.fn r.qualified)

theorem Recorded.selection (a : Recorded g q st) :
    st.model.name = q.source.model.name ∧ st.model.entries = q.source.model.entries := by
  rw [a.model,table_frame]; exact ⟨rfl,rfl⟩

theorem Recorded.index (a : Recorded g q st) (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) : Indexed q st := by
  have h := table_index plain spec bound true
  constructor
  · intro r mem; rw [a.definitions]; exact h.actions r mem
  · intro r mem; rw [a.definitions]; exact h.requested r mem

theorem Recorded.stateOf (a : Recorded g q st) (spec : SpecB0 g m q)
    (bound : Within language q) :
    Tr.stateOf st = .ok (.def_ 0,boolTuple q.program.fields.length) := by
  obtain ⟨c,h,_⟩ := source_has_checked spec bound
  have room := layout_budget bound
  rw [h.fields] at room ⊢
  have lay : Front.lay st Front.layDepth (.def_ 0) = some (boolTuple q.source.fs.length) :=
    columns_lay _ _ (by rw [a.types,table_frame]; rfl)
      (by rw [a.opaqueTypes,table_frame]; rfl) room
  rw [Tr.stateOf,a.state]
  dsimp only
  rw [lay]; rfl

structure Linked (st : Check.St) (r : Reference) (f : Surface.FnItem) : Prop where
  name : f.name.text = r.member.text
  path : st.resAt.get? (0,r.path.lo,r.path.hi) = some (.fn r.qualified)
  fn : st.fnDefs.get? r.qualified = some (f,0)

theorem Linked.resolve {r f} (a : Linked st r f) :
    CertifiedRun.resolve st r.ref.expr = .ok (f,0,r.qualified) := by
  simp only [CertifiedRun.resolve,Reference.ref,Frame.Ref.expr,Tr.refPath,pure_bind,a.path,a.fn]
  rfl

theorem Linked.refFn {r f} (a : Linked st r f) :
    Tr.refFn st r.ref.expr = .ok (f,0,r.qualified) := by
  simp only [Tr.refFn,Reference.ref,Frame.Ref.expr,Tr.refPath,pure_bind,Tr.pathKey,a.path,a.fn]
  rfl

theorem Recorded.links (a : Recorded g q st) (index : Indexed q st) :
    ∀ r ∈ references q, ∃ f ∈ q.source.methods.items, Linked st r f := by
  intro r mem
  have path := a.paths r mem
  change r ∈ [q.source.initial,q.source.step] ++ q.program.requests.map Request.written at mem
  rcases List.mem_append.mp mem with act | req
  · obtain ⟨f,hf,name,fn⟩ := index.actions r act
    exact ⟨f,hf,name,path,fn⟩
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp req
    obtain ⟨f,hf,name,_,_,fn⟩ := index.requested o ho
    exact ⟨f,hf,name,path,fn⟩

def actPair (s : Source) (i n : Surface.FnItem) : Tr.Behavior :=
  ⟨0,s.record.name.text,(i,0,s.initial.qualified),(n,0,s.step.qualified)⟩

theorem Recorded.behavior (a : Recorded g q st) (index : Indexed q st)
    (settings : SettingsOf q.source (q.program.requests.map Request.written))
    (owner : q.source.initial.owner.text = q.source.record.name.text) :
    ∃ i n, Linked st q.source.initial i ∧ Linked st q.source.step n ∧
      Tr.behaviorOf st = .ok (actPair q.source i n) := by
  obtain ⟨i,_,init⟩ := a.links index q.source.initial (.head _)
  obtain ⟨n,_,next⟩ := a.links index q.source.step (.tail _ (.head _))
  refine ⟨i,n,init,next,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := settings
  have entries : Tr.entriesIn st = .ok (st.model.entries,0) := by
    rw [Tr.entriesIn,a.selection.2,e]; rfl
  have iref : Tr.settingIn st.model.entries "init" = some q.source.initial.ref.expr := by
    rw [a.selection.2,e]; rfl
  have nref : Tr.settingIn st.model.entries "next" = some q.source.step.ref.expr := by
    rw [a.selection.2,e]; rfl
  simp only [Tr.behaviorOf,entries,iref,nref,Reference.ref,Frame.Ref.expr,Tr.refPath,
    init.path,init.fn,a.effects,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    next.path,next.fn,Bind.bind,Except.bind,pure,Except.pure]
  unfold actPair
  rw [← owner]; rfl

end F0029.B0

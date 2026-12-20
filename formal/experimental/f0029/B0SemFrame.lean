import B0SemRequests

namespace F0029.B0
open Surface Rules
open SourceSem (Res opt indexed mapM' recordGap)
set_option Elab.async false

variable {s : Source} {g : Graph} {m : String} {rs : List Reference}

def semFrame (s : Source) (ini nxt : FnItem) (ps : SemRequests) (sf : Span) :
    SourceSem.Frame where
  unit := s.file.path
  domains := []
  variants := []
  ctors := []
  aliases := []
  consts := []
  constTys := []
  state := s.record
  methods := s.methods.items
  functions := []
  init := ini
  next := nxt
  assumptions := []
  requests := ps
  deadlock := .explicit 3 false sf

theorem Declared.semSelect (d : Declared g m s rs) :
    SourceSem.selectModel m s.file.ast.items = .ok s.model := by
  have t := d.items
  generalize s.file.ast.items = items at t ⊢
  cases t <;> simp [SourceSem.selectModel,d.selected,d.unbased]

theorem semBodies (ok : ∀ f ∈ s.methods.items, Inspected s f) :
    (s.methods.items.map fun f => Expr.mk (.block f.body) f.span).findSome?
      (recordGap s.record 256) = none ∧
    s.methods.items.find? natSignature = none := by
  constructor
  · apply no_hit
    intro e mem
    obtain ⟨f,hit,rfl⟩ := List.mem_map.mp mem
    exact (ok f hit).valid
  · apply List.find?_eq_none.mpr
    intro f mem
    rw [(ok f mem).signature]; decide

set_option maxHeartbeats 1500000 in
theorem Declared.read_frame (d : Declared g m s rs)
    (ok : ∀ f ∈ s.methods.items, Inspected s f) {ini nxt ps}
    (hi : semMethod s.methods.items s.initial.member.text = .ok ini)
    (hn : semMethod s.methods.items s.step.member.text = .ok nxt)
    (hp : semRead s rs 0 = .ok ps) :
    ∃ sf, SourceSem.readFrame g m = .ok (semFrame s ini nxt ps sf) := by
  obtain ⟨a,b,c,e,p,q,u,v,x,y,es⟩ := d.settings
  obtain ⟨_,hdr⟩ := d.frame
  obtain ⟨bodies,nat⟩ := semBodies ok
  have items : SourceSem.itemsRead s.file.ast.items = .ok () := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> rfl
  have entry : SourceSem.entryItems g = .ok (s.file.path,s.file.ast.items) := by
    rw [SourceSem.entryItems,d.files]
  have entries : SourceSem.entriesRead s.model.entries = .ok () := by rw [es]; rfl
  refine ⟨y,?_⟩
  rw [SourceSem.readFrame,entry,res_ok]
  simp only [items,res_ok,d.semSelect,entries]
  have empty : (s.file.ast.items.filterMap fun | .const f => some f | _ => none) = [] := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> rfl
  have init : opt "init" (SourceSem.setting s.model.entries "init") =
      .ok (s.initial.ref.expr,p) := by rw [es]; rfl
  have next : opt "next" (SourceSem.setting s.model.entries "next") =
      .ok (s.step.ref.expr,q) := by rw [es]; rfl
  have pi : opt "init path" (SourceSem.pair s.initial.ref.expr) =
      .ok (s.initial.owner,s.initial.member) := rfl
  have pn : opt "next path" (SourceSem.pair s.step.ref.expr) =
      .ok (s.step.owner,s.step.member) := rfl
  have same := hdr.initialOwner.trans hdr.stepOwner.symm
  erw [empty,mapM',res_ok,init,res_ok,next,res_ok]
  simp only [pi,pn,res_ok]
  have mono : s.record.typeParams = [] := by have h := d.record; simp at h; exact h.1.1
  have state : opt "state struct" (s.file.ast.items.findSome? fun
      | .struct st => if st.name.text = s.initial.owner.text ∧ st.typeParams = [] then some st else none
      | _ => none) = .ok s.record := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> simp [hdr.initialOwner,mono,SourceSem.opt]
  have methods : (s.file.ast.items.foldr (fun it acc => match it with
      | .impl i => if i.ty.text = s.initial.owner.text ∧ i.traitPath.isNone ∧ i.typeParams = []
        then i.items ++ acc else acc
      | _ => acc) []) = s.methods.items := by
    have t := d.items
    have imp := d.impl
    simp at imp
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> simp [hdr.initialOwner,imp.1.1.1.1.1,imp.1.1.1.1.2,imp.1.1.2]
  have allBodies : (s.file.ast.items.flatMap fun
      | .impl i => i.items.map fun f => Expr.mk (.block f.body) f.span
      | .fn f => [Expr.mk (.block f.body) f.span]
      | _ => []) = s.methods.items.map fun f => Expr.mk (.block f.body) f.span := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> simp
  have funcs : (s.file.ast.items.filterMap fun | .fn f => some f | _ => none) = [] := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> rfl
  have binds : (indexed 0 s.model.entries).filterMap (fun
      | (i, .const n v _) => some (n.text, i, v)
      | _ => none) = [] := by rw [es]; rfl
  unfold natSignature at nat
  erw [ite_eq_right (fun hn => hn same),state,res_ok,allBodies,binds,List.map_nil,List.append_nil,
    bodies,methods,funcs,List.append_nil,nat]
  have ass : SourceSem.settingAt s.model.entries "assumptions" = none := by rw [es]; rfl
  have inv : SourceSem.settingAt s.model.entries "invariants" =
      some (2,.mk (.seq (rs.map (·.ref.expr))) x,u) := by rw [es]; rfl
  have dead : SourceSem.settingAt s.model.entries "deadlock" =
      some (3,.mk (.bool false) y,v) := by rw [es]; rfl
  have pure_ok {α} (a : α) : (pure a : Res α) = .ok a := rfl
  unfold semMethod at hi hn
  simp only [pure_ok,res_ok,hi,hn,ass,inv,SourceSem.readList,dead]
  unfold semRead at hp
  erw [hp,res_ok]
  rw [es]
  have t := d.items
  generalize s.file.ast.items = xs at t ⊢
  cases t <;> rfl

/-- The frame carries the original source bodies. The declaration order,
    occurrence numbers and spans are fixed before interpreting any body. -/
theorem source_frame {q} (spec : SpecB0 g m q) (bound : Within language q) :
    let s := q.source
    ∃ bs xs preds reqs ini nxt pairs sf ei en,
      q.program = ⟨s.fs,bs,xs,preds,reqs⟩ ∧
      SourceSem.readFrame g m = .ok (semFrame s ini nxt pairs sf) ∧
      BodyInfo ini .action false s.record.name.text ei ∧
      (assignments s.fs s.record.name.text initialValue ei).Yields bs ∧
      BodyInfo nxt .action true s.record.name.text en ∧
      (assignments s.fs s.record.name.text (live s.fs) en).Yields xs ∧
      SemLinks s preds reqs 0 pairs := by
  obtain ⟨rs,decl,h⟩ := spec.1
  have d := declared decl
  have ok := d.inspected h bound
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,init,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,step,h⟩ := bind_iff.mp h
  obtain ⟨_,preds,h⟩ := bind_iff.mp h
  obtain ⟨_,reqs,h⟩ := bind_iff.mp h
  obtain ⟨_,first,bi⟩ := action_info hi
  obtain ⟨_,second,bn⟩ := action_info hn
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  obtain ⟨_,read,links⟩ := sem_requests d (mapped preds) (mapped reqs)
  obtain ⟨_,frame⟩ := d.read_frame ok (semMethod_of_find nd first)
    (semMethod_of_find nd second) read
  exact ⟨_,_,_,_,_,_,_,_,_,_,(pure_iff.mp h).symm,frame,bi,init,bn,step,links⟩

run_cmd Induction.audit ``source_frame
#print axioms source_frame
run_cmd Induction.audit ``Declared.read_frame
#print axioms Declared.read_frame

end F0029.B0

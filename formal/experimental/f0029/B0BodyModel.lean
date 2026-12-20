import B0BodyLoop

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Family.Decl Rules

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program}
  {st : St} {q : Reading} {r : Reference} {f : FnItem}

theorem Across.back {xs : List α} {ys : List β} {P : α → β → Prop} (h : Across P xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, P x y := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,.head _,head⟩
    obtain ⟨x,hx,h⟩ := ih y m
    exact ⟨x,.tail _ hx,h⟩

theorem Declared.installed (d : Declared g m s rs) (plain : Plain g m)
    (h : (program s rs).Yields p) (owner : r.owner.text = s.record.name.text)
    (mem : f ∈ s.methods.items) (name : f.name.text = r.member.text) :
    methodKey s f = r.qualified ∧
    (tableState g s true).fnDefs.get? r.qualified = some (f,0) ∧
    (tableState g s true).callables.get? r.qualified = some (Methods.callable (namesOf s) 0 f) := by
  have i := d.impl
  simp only [Bool.and_eq_true,beq_iff_eq] at i
  have key : methodKey s f = r.qualified := by
    simp [methodKey,header,Pipeline.Surface.Tr.Fragment.headerKey,i.1.1.1.1.1,owner,name,
      Reference.qualified]
  rw [← key]
  exact ⟨rfl,((d.tables plain h true).installed (header s f) (List.mem_map_of_mem mem)).symm⟩

structure Calls (s : Source) (rs : List Reference) (st : St) : Prop where
  init : st.callables.get? s.initial.qualified = some (.action [] (.def_ 0))
  next : st.callables.get? s.step.qualified = some (.action [.def_ 0] (.def_ 0))
  pred : ∀ r ∈ rs, st.callables.get? r.qualified = some (.fn [.def_ 0] .bool)

theorem calls (plain : Plain g m) (spec : SpecB0 g m q) (bound : Within language q) :
    Calls q.source (writtenRefs q) (tableState g q.source true) := by
  obtain ⟨rs,decls,h⟩ := spec.1
  obtain ⟨_,origin,_⟩ := source_has_checked spec bound
  have d := declared decls
  have use (r : Reference) (f : FnItem) := d.installed (r := r) (f := f) plain h
  have refs := origin.header.owners
  have i := origin.header.initialOwner
  have n := origin.header.stepOwner
  rcases q with ⟨s,p⟩
  change (program s rs).Yields p at h
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,hp,h⟩ := bind_iff.mp h
  obtain ⟨_,hr,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  constructor
  · obtain ⟨a,ha,b⟩ := action_info hi
    have hit := List.find?_some ha
    have c := (use _ a i (List.mem_of_find?_eq_some ha) (eq_of_beq hit)).2.2
    simpa [Methods.callable,Methods.parameterTypes,b.kind,b.args,b.self] using c
  · obtain ⟨a,ha,b⟩ := action_info hn
    have hit := List.find?_some ha
    have c := (use _ a n (List.mem_of_find?_eq_some ha) (eq_of_beq hit)).2.2
    simpa [Methods.callable,Methods.parameterTypes,b.kind,b.args,b.self] using c
  · intro r mem
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,ha,pa⟩ := (mapped hp).back _ (List.get_mem _ o.target)
    obtain ⟨name,_,b,_⟩ := predicate_read pa
    have c := (use _ a (refs o.written (List.mem_map_of_mem ho)) (List.mem_filter.mp ha).1
      (by rw [name]; exact (written_requests (mapped hr)).2 o ho)).2.2
    simpa [Methods.callable,Methods.parameterTypes,b.kind,b.args,b.self] using c

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

def modelOut (s : Source) (rs : List Reference) (st : St) :=
  lowered 0 st s.initial.ref s.step.ref (rs.map Reference.ref)

def modelInfo (rs : List Reference) : ModelInfo :=
  {invariants := (rs.map Reference.ref).map Family.Decl.key, deadlock := false}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Calls.lower (c : Calls s rs st) (r : Root st) (h : SettingsOf s rs)
    (model : st.model.entries = s.model.entries) :
    (Check.lowerModel false).run st = .ok (modelInfo rs,modelOut s rs st) := by
  obtain ⟨a,b,u,v,p,q,x,y,t,z,entries⟩ := h
  have e := model.trans entries
  rw [show rs.map (·.ref.expr) = (rs.map Reference.ref).map Frame.Ref.expr by
    rw [List.map_map]; rfl] at e
  let tail : List (String × Expr) := [
    ("invariants",.mk (.seq ((rs.map Reference.ref).map Frame.Ref.expr)) t),
    ("deadlock",.mk (.bool false) z)]
  have acts := Family.Decl.behavior (id := 0) r s.initial.ref s.step.ref tail st.model.name
    c.init c.next
  unfold Check.lowerModel
  rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,
    show (st,st).1.model.entries = _ from e]
  generalize stepEq : (fun (e : ModelEntry) (_ : ModelInfo × _ × _ × _) => _) = step
  have scan : (forIn st.model.entries ({}, [], none, []) step).run st =
      .ok (({}, ("init",s.initial.ref.expr)::("next",s.step.ref.expr)::tail, none, []),st) := by
    rw [e,← stepEq]; rfl
  rw [e] at scan
  rw [scan,ok_bind]
  clear stepEq scan step
  rw [StateT.run_bind]
  erw [StateT.run_pure,pure_bind,StateT.run_bind,acts,ok_bind,StateT.run_bind,
    StateT.run_modify,pure_bind]
  erw [StateT.run_bind,StateT.run_bind]
  generalize invEq : (fun (e : Expr) (_ : List String) => _) = inv
  have root : Root (after 0 st s.initial.ref s.step.ref) :=
    ⟨r.cur,r.root,r.uses,r.record,r.mono,r.synthetic,r.dispatch⟩
  have run := predicates (id := 0) (rs.map Reference.ref) inv (by
    intro p _ u h hit acc
    rw [← invEq,StateT.run_bind,method_ref h p "invariants" hit,ok_bind]
    simp; rfl) root (by
      intro p mem; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem; exact c.pred j hj) []
  erw [run,ok_bind,StateT.run_bind,StateT.run_pure,pure_bind]
  rfl

end F0029.B0

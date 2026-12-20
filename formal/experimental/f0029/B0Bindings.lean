import B0State

namespace F0029.B0
open Surface Rules
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program} {q : Reading}

theorem selection (h : (declarations g m).Yields (s,rs)) : g.models = [m] := by
  unfold declarations at h
  split at h <;> try exact (stop_iff.mp h).elim
  simp only [ensure_bind] at h
  obtain ⟨_,_,h⟩ := h
  split at h <;> try exact (stop_iff.mp h).elim
  split at h <;> try exact (stop_iff.mp h).elim
  split at h <;> try exact (stop_iff.mp h).elim
  exact eq_of_beq (Bool.and_eq_true_iff.mp (ensure_bind.mp h).1).1

theorem written_requests {ps : List (Predicate n)} {qs : List (Request ps.length)}
    (links : Across (fun r q => (request ps r).Yields q) rs qs) :
    rs = qs.map Request.written ∧ ∀ q ∈ qs, (ps.get q.target).decl.name.text = q.written.member.text := by
  induction links with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨i,found,eq⟩ := bind_iff.mp head
    cases pure_iff.mp eq
    have hit := List.find?_some (demanded found)
    exact ⟨by rw [List.map_cons,ih.1],List.forall_mem_cons.mpr ⟨eq_of_beq hit,ih.2⟩⟩

private theorem pred_sites {fs : List Ident} {xs : List FnItem} {ps : List (Predicate fs.length)}
    (links : Across (fun f p => (predicate fs f).Yields p) xs ps) :
    ∀ p ∈ ps, ∃ f ∈ xs, f.name = p.decl.name ∧ f.span = p.decl.site := by
  induction links with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨_,h⟩ := ensure_bind.mp head
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    cases pure_iff.mp h
    refine List.forall_mem_cons.mpr ⟨⟨_,.head _,rfl,rfl⟩,?_⟩
    intro p hp
    obtain ⟨f,mem,eq⟩ := ih p hp
    exact ⟨f,.tail _ mem,eq⟩

structure Bindings (s : Source) (p : Program) : Prop where
  written : SettingsOf s (p.requests.map Request.written)
  actions : ∀ r ∈ [s.initial,s.step], ∃ f ∈ s.methods.items, f.name.text = r.member.text
  requested : ∀ r ∈ p.requests, ∃ f ∈ s.methods.items,
    f.name.text = r.written.member.text ∧ f.name = (p.predicates.get r.target).decl.name ∧
    f.span = (p.predicates.get r.target).decl.site

theorem Declared.bindings (d : Declared g m s rs) (h : (program s rs).Yields p) : Bindings s p := by
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,hp,h⟩ := bind_iff.mp h
  obtain ⟨_,hr,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  obtain ⟨same,keys⟩ := written_requests (mapped hr)
  refine ⟨by rw [same] at d; exact d.settings,?_,?_⟩
  · obtain ⟨i,fi,_⟩ := action_info hi
    obtain ⟨n,fn,_⟩ := action_info hn
    have ki := List.find?_some fi
    have kn := List.find?_some fn
    exact List.forall_mem_cons.mpr ⟨⟨i,List.mem_of_find?_eq_some fi,eq_of_beq ki⟩,
      List.forall_mem_cons.mpr ⟨⟨n,List.mem_of_find?_eq_some fn,eq_of_beq kn⟩,by simp⟩⟩
  · intro r mem
    obtain ⟨f,hf,eq,site⟩ := pred_sites (mapped hp) _ (List.get_mem _ r.target)
    exact ⟨f,(List.mem_filter.mp hf).1,by rw [eq]; exact keys _ mem,eq,site⟩

structure Indexed (q : Reading) (st : Check.St) : Prop where
  actions : ∀ r ∈ [q.source.initial,q.source.step], ∃ f ∈ q.source.methods.items,
    f.name.text = r.member.text ∧ st.fnDefs.get? r.qualified = some (f,0)
  requested : ∀ r ∈ q.program.requests, ∃ f ∈ q.source.methods.items,
    f.name.text = r.written.member.text ∧ f.name = (q.program.predicates.get r.target).decl.name ∧
    f.span = (q.program.predicates.get r.target).decl.site ∧
    st.fnDefs.get? r.written.qualified = some (f,0)

theorem table_index (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) (record : Bool) : Indexed q (tableState g q.source record) := by
  obtain ⟨rs,decls,h⟩ := spec.1
  have d := declared decls
  have b := d.bindings h
  obtain ⟨c,origin,_⟩ := source_has_checked spec bound
  have lookup (r : Reference) (f : FnItem) (mem : f ∈ q.source.methods.items)
      (owner : r.owner.text = q.source.record.name.text) (name : f.name.text = r.member.text) :
      (tableState g q.source record).fnDefs.get? r.qualified = some (f,0) := by
    have i := d.impl
    simp only [Bool.and_eq_true,beq_iff_eq] at i
    have hit := ((d.tables plain h record).installed (header q.source f) (List.mem_map_of_mem mem)).2
    simpa [Reference.qualified,header,Pipeline.Surface.Tr.Fragment.headerKey,i.1.1.1.1.1,owner,name] using hit
  constructor
  · intro r mem
    obtain ⟨f,hf,name⟩ := b.actions r mem
    refine ⟨f,hf,name,lookup _ _ hf ?_ name⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact origin.header.initialOwner
    · exact origin.header.stepOwner
  · intro r mem
    obtain ⟨f,hf,name,id,site⟩ := b.requested r mem
    exact ⟨f,hf,name,id,site,lookup _ _ hf (origin.header.owners _ (List.mem_map_of_mem mem)) name⟩

run_cmd Induction.audit ``table_index
#print axioms table_index
end F0029.B0

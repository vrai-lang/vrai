import B1SetupBounds

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {starts : List SourceSem.Val} {u : Frame.Input}

private theorem select (items : List Item) (owner : String) :
    items.filterMap (fun
      | .struct r => if r.name.text == owner then some r else none
      | _ => none) = (records items).filter (fun r => r.name.text == owner) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    unfold records at ih ⊢
    cases x <;> try exact ih
    next r =>
      cases eq : r.name.text == owner <;> simp only [List.filterMap_cons,eq,ih] <;> simp [eq]

-- Exactly the prefix needed by Pass.production. No successful machine
-- computation is assumed, and nothing is claimed about the globals loop.
theorem setup (s : Formed g c h q) (room : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (aligned : ctx.frame.state = h.state) (a : Aligned h u) :
    Prepared h ctx u ∧ ∃ i, Original h i ∧
      Pass.Setup h.items u h.state i (base h.state) (packed (columns h.state)) (generated h.state) := by
  obtain ⟨i,decl⟩ := originalOf s
  have p := prepare s room ready aligned a
  refine ⟨p,i,decl,select _ _ |>.trans ?_,decl.impl,?_,p.env,p.packed,(bounds p).1⟩
  · simp [decl.one,a.init.1]
  · have checks := decl.checked
    have names := namesOf s
    have methods := names.methods
    rw [decl.methods] at methods
    rw [a.init.1,a.next.1,a.init.2,a.next.2]
    simp only [Bool.and_eq_true,and_assoc] at checks ⊢
    obtain ⟨tp,ds,_,own,ip,bs,tr,ta,ty⟩ := checks
    exact ⟨tp,ds,own,ty,ip,tr,ta,bs,methods,names.functions,beq_self_eq_true _,
      beq_self_eq_true _,decl.different⟩

theorem packedSome (t : Machine.Term) (ts : List Machine.Term) :
    ∃ e, Machine.pack Machine.Term.conj (t :: ts) = some e := by
  induction ts generalizing t with
  | nil => exact ⟨t,rfl⟩
  | cons x xs ih =>
    obtain ⟨e,ok⟩ := ih x
    exact ⟨.conj t e,by rw [Machine.pack,ok]; rfl⟩

-- Each direct range contributes a check site. The whole conjunction
-- consumes one physical predicate slot regardless of the site count.
structure Inventory (st : StructItem) (l : Layout) : Prop where
  sites : l.binding.generated = (intervals st).map Interval.site
  slots : l.binding.slots = ((generated st).toList.map fun _ => Scope.Slot.generated) ++
    (List.range l.sites.length).map Scope.Slot.request
  offset :
    (intervals st = [] ∧ generated st = none ∧ l.delta = 0) ∨
    (intervals st ≠ [] ∧ (∃ t, generated st = some t) ∧ l.delta = 1 ∧
      l.binding.reads (.predicateFalse 0) = some .generated)
  requests : ∀ {i r}, l.sites[i]? = some r → atSlot l i r

theorem inventory (s : Formed g c h q) (p : Prepared h ctx u)
    (frame : B1.Matches ctx.frame q.reading.layout) : Inventory h.state q.reading.layout := by
  have sites := frame.2.2.2.1.symm.trans (bounds p).2
  have pos := s.positions
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at pos
  have slots := pos.1.1.2
  rw [sites] at slots
  refine ⟨sites,?_,?_,fun hit => ordered_at s.positions hit⟩
  · rw [slots]
    unfold generated
    cases intervals h.state with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons]
      obtain ⟨_,e⟩ := packedSome (x.term h.state.fields.length) (xs.map (Interval.term _))
      rw [List.map_cons,e]; rfl
  · cases v : intervals h.state with
    | nil => exact .inl ⟨rfl,by rw [generated,v]; rfl,by simp [Layout.delta,sites,v]⟩
    | cons x xs =>
      refine .inr ⟨List.cons_ne_nil _ _,?_,by simp [Layout.delta,sites,v],?_⟩
      · rw [generated,v,List.map_cons]
        exact packedSome _ _
      · simp [Scope.Binding.reads,slots,v]

#print axioms setup
#print axioms inventory
end B1.V1.SetupProof

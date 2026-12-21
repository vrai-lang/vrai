import ProductionPlan

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

private theorem int (z : Int) {Γ} : Nonempty (Machine.Value Γ (.int z) .int) :=
  ⟨.piece (.raw (t := .scalar .int) rfl rfl (.int z (.inl rfl)))⟩

-- The index counts *all* fields, even when only one field is bounded.
theorem intervalTyped {ctx} (prep : Prepared h ctx u) (r : Interval)
    (mem : r ∈ intervals h.state) :
    Nonempty (Machine.Predicate (packed (columns h.state)) (r.term h.state.fields.length)) := by
  obtain ⟨⟨f,j⟩,inFields,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,eq,atI,d,_⟩ := fieldAt prep inFields
  have info : r.site.field = i.val ∧ ((columns h.state).get i).slot = .int := by
    rw [atI,Column.slot]
    cases f with
    | mk name t sp =>
      generalize (make _).kind = k at d ⊢
      change Direct t k at d
      cases d <;> simp only [interval] at hit <;> try contradiction
      cases hit
      exact ⟨eq.symm,rfl⟩
  let Γ := Machine.Context.receiver (packed (columns h.state))
  have sc : Receiver.Scope (columns h.state) [] Γ := ⟨by intro x b pick; contradiction,rfl⟩
  have column := Receiver.evidence (Φ := Machine.Signatures.empty) sc i
  have len : (columns h.state).length = h.state.fields.length := by simp [columns]
  rw [info.2,path] at column
  simp only [len] at column
  obtain ⟨x⟩ := column
  obtain ⟨lo⟩ := int (Γ := Γ) r.lo
  obtain ⟨hi⟩ := int (Γ := Γ) r.hi
  rw [Interval.term,info.1]
  exact ⟨.member x (.range lo hi)⟩

theorem packTyped {st t} (xs : List Machine.Term)
    (all : ∀ e ∈ xs, Nonempty (Machine.Predicate st e))
    (hit : Machine.pack Machine.Term.conj xs = some t) :
    Nonempty (Machine.Predicate st t) := by
  induction xs generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head⟩ := all x List.mem_cons_self
    cases xs with
    | nil => cases hit; exact ⟨head⟩
    | cons y ys =>
      obtain ⟨z,eq⟩ := packedSome y ys
      obtain ⟨tail⟩ := ih (fun a m => all a (List.mem_cons_of_mem x m)) eq
      rw [Machine.pack,eq] at hit
      cases hit
      exact ⟨.conj head tail⟩

theorem checks {ctx} (prep : Prepared h ctx u)
    (named : Nonempty (Machine.Evidence (Machine.Predicate (packed (columns h.state))) ts)) :
    Nonempty (Machine.Evidence (Machine.Predicate (packed (columns h.state)))
      ((generated h.state).toList ++ ts)) := by
  cases hit : generated h.state with
  | none => exact named
  | some t =>
    obtain ⟨tail⟩ := named
    have typed : Nonempty (Machine.Predicate (packed (columns h.state)) t) := by
      apply packTyped _ _ hit
      intro e m
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
      exact intervalTyped prep r mem
    obtain ⟨head⟩ := typed
    exact ⟨.cons head tail⟩

end B1.V1.Production

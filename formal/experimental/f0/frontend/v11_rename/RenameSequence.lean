import RenameAction

/-!
# Operations on ordered sequences

A sequence is related pointwise, in contrast to iteration over a set.
Only indices that are the same under both evaluations may select an
element, an update position or the ends of a slice.
-/

namespace F0.V11.Rename

variable {n : Nat} {s : Shape} {σ : List Nat} {x y : V}

theorem seqPair (h : Pair n σ (.seq s) x y) :
    ∃ xs, x = .list xs ∧ y = .list (xs.map (s.ren (act σ))) ∧ ∀ z ∈ xs, s.fits n z = true := by
  obtain ⟨fit, rfl⟩ := h
  obtain ⟨xs, rfl, f⟩ := fits_seq.mp fit
  exact ⟨xs, rfl, rfl, f⟩

theorem seqSize : Operator n .len [.seq s] .plain := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a; cases a
  obtain ⟨_, rfl, rfl, _⟩ := seqPair u
  simp only [apply, opList, List.length_map] at l r
  cases l; cases r
  exact plain _

theorem counted {xs : List V} {v j} (h : nth xs j = some v) : v ∈ xs := by
  induction xs generalizing j with
  | nil => cases h
  | cons x xs ih =>
    cases j with
    | zero => cases h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem atIndex : Operator n .at [.seq s, .plain] s := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a
  cases a; rename_i i a; cases a
  obtain ⟨xs, rfl, rfl, fit⟩ := seqPair u
  cases i.eq
  rename_i idx
  cases idx <;> try contradiction
  rename_i j
  simp only [apply, opListWith, opAt, nth_map] at l r
  split at l <;> rename_i h
  · cases l
  · rw [ite_eq_right h] at r
    cases e : nth xs j.toNat with
    | none => rw [e] at l; cases l
    | some v =>
      rw [e] at l r
      cases l; cases r
      exact ⟨fit _ (counted e), rfl⟩

theorem seqConcat : Operator n .concat [.seq s, .seq s] (.seq s) := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a
  cases a; rename_i v a; cases a
  obtain ⟨xs, rfl, rfl, f⟩ := seqPair u
  obtain ⟨ys, rfl, rfl, g⟩ := seqPair v
  cases l; cases r
  exact ⟨fits_seq.mpr ⟨_, rfl, List.forall_mem_append.mpr ⟨f, g⟩⟩,
    by simp only [Shape.ren, List.map_append]⟩

theorem seqPush : Operator n .push [.seq s, s] (.seq s) := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a
  cases a; rename_i v a; cases a
  obtain ⟨xs, rfl, rfl, f⟩ := seqPair u
  obtain ⟨g, rfl⟩ := v
  cases l; cases r
  refine ⟨fits_seq.mpr ⟨_, rfl, List.forall_mem_append.mpr ⟨f, ?_⟩⟩,
    by simp only [Shape.ren, List.map_append, List.map_cons, List.map_nil]⟩
  simpa using g

theorem seqSlice : Operator n .slice [.seq s, .plain, .plain] (.seq s) := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a
  cases a; rename_i lo a
  cases a; rename_i hi a; cases a
  obtain ⟨_, rfl, rfl, f⟩ := seqPair u
  cases lo.eq; cases hi.eq
  have operands : ∀ {xs : List V} {i j w}, apply .slice [.list xs, i, j] = .ok w →
      ∃ a b, i = .int a ∧ j = .int b := by
    intro xs i j w _
    cases i <;> cases j <;> try contradiction
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨_, _, rfl, rfl⟩ := operands l
  simp only [apply, opSlice, List.length_map] at l r
  split at l <;> rename_i h
  · cases l
  · rw [ite_eq_right h] at r
    cases l; cases r
    exact ⟨fits_seq.mpr ⟨_, rfl, fun v m => f v (List.mem_of_mem_take (List.mem_of_mem_drop m))⟩,
      by simp only [Shape.ren, List.map_drop, List.map_take]⟩

theorem replaceAt {xs : List V} {i u ys} (f : ∀ v ∈ xs, s.fits n v = true)
    (a : s.fits n u = true) (e : setNth u xs i = some ys) (g : V → V) :
    (∀ v ∈ ys, s.fits n v = true) ∧ setNth (g u) (xs.map g) i = some (ys.map g) := by
  induction xs generalizing i ys with
  | nil => cases e
  | cons x xs ih =>
    obtain ⟨ok, rest⟩ := List.forall_mem_cons.mp f
    cases i with
    | zero =>
      cases e
      exact ⟨List.forall_mem_cons.mpr ⟨a, rest⟩, rfl⟩
    | succ i =>
      simp only [setNth, Option.map_eq_some_iff] at e
      obtain ⟨zs, done, rfl⟩ := e
      obtain ⟨fits, value⟩ := ih rest done
      exact ⟨List.forall_mem_cons.mpr ⟨ok, fits⟩, by simp [setNth, value]⟩

theorem seqUpdate : Operator n .setAt [.seq s, .plain, s] (.seq s) := by
  rintro σ _ _ _ _ _ a l r
  cases a; rename_i u a
  cases a; rename_i i a
  cases a; rename_i v a; cases a
  obtain ⟨xs, rfl, rfl, f⟩ := seqPair u
  obtain ⟨ok, rfl⟩ := v
  cases i.eq
  have index : ∀ {xs : List V} {i z w}, apply .setAt [.list xs, i, z] = .ok w →
      ∃ a, i = .int a := by
    intro xs i z w _
    cases i <;> try contradiction
    exact ⟨_, rfl⟩
  obtain ⟨_, rfl⟩ := index l
  simp only [apply, opSetAt] at l r
  split at l <;> rename_i h
  · cases l
  · rw [ite_eq_right h] at r
    simp only [orFault] at l
    split at l <;> try contradiction
    rename_i e
    obtain ⟨ys, set, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨g, eq⟩ := replaceAt f ok set (s.ren (act σ))
    rw [eq] at r
    cases l; cases r
    exact ⟨fits_seq.mpr ⟨_, rfl, g⟩, rfl⟩

end F0.V11.Rename

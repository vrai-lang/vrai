import FilterResponse

/-!
# Finite detours before serving a weak clause

A change of a fair action can be enabled and still be excluded by a state
constraint. For weak fairness we may take a different admitted step while
holding the same place in a round robin, if a natural number decreases.
The turn ends when the clause is disabled or served. This argument does
not allow skipping an intermittent strong obligation.
-/

namespace F0.V11.Progress.Recovery

def CanServe (c : Context) (f : Fairness) (rank : V → Nat) : Prop :=
  ∀ v, c.Within v → ∀ k ∈ f.clauses,
    f.Disabled k v ∨ (∃ w, c.Goes v w ∧ f.Takes k v w) ∨
      ∃ w, c.Goes v w ∧ rank w < rank v

private structure Turn (c : Context) (f : Fairness) where
  state : V
  order : List Clause
  here : c.Within state
  members : ∀ k, k ∈ order ↔ k ∈ f.clauses

variable {c : Context} {f : Fairness} {rank : V → Nat}

private def Move (rank : V → Nat) (a b : Turn c f) : Prop :=
  (b.state = a.state ∨ c.Goes a.state b.state) ∧
  ((a.order = [] ∧ b.order = []) ∨
   (b.order = a.order ∧ rank b.state < rank a.state) ∨
   ∃ k ks, a.order = k :: ks ∧ b.order = ks ++ [k] ∧
     (f.Disabled k a.state ∨ f.Takes k a.state b.state))

private theorem next (serve : CanServe c f rank) (a : Turn c f) : ∃ b, Move rank a b := by
  cases e : a.order with
  | nil => exact ⟨a, .inl rfl, .inl ⟨e, e⟩⟩
  | cons k ks =>
    have same : ∀ l, l ∈ ks ++ [k] ↔ l ∈ f.clauses := by
      intro l
      rw [← a.members, e]
      simp [or_comm]
    have m : k ∈ f.clauses := (a.members k).mp (e.symm ▸ List.mem_cons_self)
    rcases serve a.state a.here k m with off | ⟨w, edge, take⟩ | ⟨w, edge, drop⟩
    · exact ⟨⟨a.state, _, a.here, same⟩, .inl rfl, .inr (.inr ⟨k, ks, e, rfl, .inl off⟩)⟩
    · exact ⟨⟨w, _, .step a.here edge.1 edge.2, same⟩, .inr edge, .inr (.inr ⟨k, ks, e, rfl, .inr take⟩)⟩
    · exact ⟨⟨w, _, .step a.here edge.1 edge.2, a.members⟩, .inr edge, .inr (.inl ⟨rfl, drop⟩)⟩

/-- A turn cannot last forever. -/
private theorem rotate (t : Nat → Turn c f) (step : ∀ n, Move rank (t n) (t (n+1)))
    {k : Clause} {ks : List Clause} {n : Nat} (queue : (t n).order = k :: ks) :
    ∃ i, n ≤ i ∧ (t (i+1)).order = ks ++ [k] ∧
      (f.Disabled k (t i).state ∨ f.Takes k (t i).state (t (i+1)).state) := by
  generalize size : rank (t n).state = d
  induction d using Nat.strongRecOn generalizing n with
  | ind d ih =>
    rcases (step n).2 with ⟨empty, _⟩ | ⟨held, less⟩ | ⟨l, ls, front, rotated, served⟩
    · simp [queue] at empty
    · obtain ⟨i, le, h⟩ := ih _ (size ▸ less) (held.trans queue) rfl
      exact ⟨i, by omega, h⟩
    · cases front.symm.trans queue
      exact ⟨n, Nat.le_refl _, rotated, served⟩

private theorem visit (t : Nat → Turn c f) (step : ∀ n, Move rank (t n) (t (n+1))) (k : Clause)
    (xs : List Clause) (n : Nat) (ys : List Clause) (queue : (t n).order = xs ++ k :: ys) :
    ∃ i, n ≤ i ∧ (f.Disabled k (t i).state ∨ f.Takes k (t i).state (t (i+1)).state) := by
  induction xs generalizing n ys with
  | nil =>
    obtain ⟨i, le, _, h⟩ := rotate t step (k := k) (ks := ys) queue
    exact ⟨i, le, h⟩
  | cons x xs later =>
    obtain ⟨j, ge, rotated, _⟩ := rotate t step (k := x) (ks := xs ++ k :: ys) queue
    obtain ⟨i, le, h⟩ := later (j+1) (ys ++ [x]) (by simpa using rotated)
    exact ⟨i, by omega, h⟩

theorem continues (weak : ∀ k ∈ f.clauses, k.strong = false)
    (serve : CanServe c f rank) {v} (inside : c.Within v) : Filter.Continues c f v := by
  classical
  let start : Turn c f := ⟨v, f.clauses, inside, fun _ => Iff.rfl⟩
  let t : Nat → Turn c f := Nat.rec start fun _ a => (next serve a).choose
  have step : ∀ n, Move rank (t n) (t (n+1)) := fun n => (next serve (t n)).choose_spec
  refine ⟨fun n => (t n).state, rfl, fun n => (step n).1, fun k m => ?_⟩
  unfold Fairness.Keeps
  rw [weak k m]
  by_cases often : ∀ i, ∃ j, i ≤ j ∧ f.Takes k (t j).state (t (j+1)).state
  · exact .inr often
  obtain ⟨n, never⟩ := Classical.not_forall.mp often
  refine .inl (fun i => ?_)
  obtain ⟨xs, ys, e⟩ := List.append_of_mem (((t (max i n)).members k).mpr m)
  obtain ⟨j, le, off⟩ := visit t step k xs _ ys e
  exact ⟨j, by omega, off.resolve_right (fun h => never ⟨j, by omega, h⟩)⟩

end F0.V11.Progress.Recovery

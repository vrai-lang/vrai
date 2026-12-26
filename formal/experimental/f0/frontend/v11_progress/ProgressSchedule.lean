import Progress

/-!
# A fair continuation for weak and strong clauses

A fixed round-robin can miss a clause enabled only on somebody else's turns. Instead keep a queue and
move only the first enabled clause to the back. Each time a waiting clause is enabled it either gets
service or has strictly fewer clauses ahead. This constructs one fair continuation, not a restriction
on the behaviors on which the progress proof has to work.
-/

namespace F0.V11.Progress

private def advance (f : Fairness) (v : V) : List Clause → V × List Clause
  | [] => (v, [])
  | k :: ks =>
    match f.changes k v with
    | .ok (w :: _) => (w, ks ++ [k])
    | _ =>
      let a := advance f v ks
      (a.1, k :: a.2)

private theorem advance_mem (f : Fairness) (v : V) (q : List Clause) (k : Clause) :
    k ∈ (advance f v q).2 ↔ k ∈ q := by
  induction q with
  | nil => exact Iff.rfl
  | cons l ls ih =>
    rw [advance]
    split
    · simp [or_comm]
    · simp only [List.mem_cons, ih]

private theorem advance_step (f : Fairness) (v : V) (q : List Clause) :
    (advance f v q).1 = v ∨ ∃ k ∈ q, f.Takes k v (advance f v q).1 := by
  induction q with
  | nil => exact .inl rfl
  | cons l ls ih =>
    rw [advance]
    split
    · rename_i w ws e
      exact .inr ⟨l, List.mem_cons_self, _, e, List.mem_cons_self⟩
    · exact ih.imp id fun ⟨k, m, t⟩ => ⟨k, List.mem_cons_of_mem _ m, t⟩

/-- Follow one occurrence, even when the same clause is listed twice. -/
private theorem advance_wait {f : Fairness} {v : V} {k : Clause}
    (total : ∃ ws, f.changes k v = .ok ws) (xs ys : List Clause)
    (wait : ¬ f.Takes k v (advance f v (xs ++ k :: ys)).1) :
    ∃ a b : List Clause, (advance f v (xs ++ k :: ys)).2 = a ++ k :: b ∧ a.length ≤ xs.length ∧
      (a.length < xs.length ∨ f.Disabled k v) := by
  induction xs with
  | nil =>
    obtain ⟨ws, e⟩ := total
    simp only [List.nil_append, advance, e] at wait ⊢
    cases ws with
    | nil => exact ⟨[], (advance f v ys).2, rfl, Nat.le_refl _, .inr e⟩
    | cons w ws => exact absurd ⟨_, e, List.mem_cons_self⟩ wait
  | cons l ls ih =>
    let tail := ls ++ k :: ys
    have move : (advance f v (l :: tail)).2 = tail ++ [l] ∨
        advance f v (l :: tail) = ((advance f v tail).1, l :: (advance f v tail).2) := by
      rw [advance]
      split
      · exact .inl rfl
      · exact .inr rfl
    rw [List.cons_append] at wait ⊢
    rcases move with served | skipped
    · exact ⟨ls, ys ++ [l], by rw [served]; simp [tail], by simp, .inl (Nat.lt_succ_self _)⟩
    · rw [skipped] at wait ⊢
      obtain ⟨a, b, eq, le, off⟩ := ih wait
      exact ⟨l :: a, b, congrArg (l :: ·) eq, Nat.succ_le_succ le, off.imp Nat.succ_lt_succ id⟩

private def turns (f : Fairness) (v : V) : Nat → V × List Clause
  | 0 => (v, f.clauses)
  | n + 1 => advance f (turns f v n).1 (turns f v n).2

/-- Schedule changes in a transition relation, which may include an admission check.
Enabledness is always that of the original action. -/
theorem servesOn (edge : V → V → Prop) {f : Fairness} {I : V → Prop}
    (answers : ∀ v, I v → ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws)
    (part : ∀ v, I v → ∀ k ∈ f.clauses, ∀ w, f.Takes k v w → edge v w)
    (closed : ∀ v, I v → ∀ w, edge v w → I w) {v} (inside : I v) :
    ∃ σ : Nat → V, σ 0 = v ∧ (∀ n, σ (n+1) = σ n ∨ edge (σ n) (σ (n+1))) ∧ f.Fair σ := by
  let σ := fun n => (turns f v n).1
  let q := fun n => (turns f v n).2
  have mem : ∀ n k, k ∈ q n ↔ k ∈ f.clauses := by
    intro n k
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (advance_mem f (σ n) (q n) k).trans ih
  have step : ∀ n, I (σ n) → σ (n + 1) = σ n ∨ edge (σ n) (σ (n + 1)) := by
    intro n i
    exact (advance_step f (σ n) (q n)).imp id fun ⟨k, m, t⟩ => part _ i k ((mem n k).mp m) _ t
  have inv : ∀ n, I (σ n) := by
    intro n
    induction n with
    | zero => exact inside
    | succ n ih =>
      rcases step n ih with eq | edge
      · rw [eq]; exact ih
      · exact closed _ ih _ edge
  refine ⟨σ, rfl, fun n => step n (inv n), fun k m => ?_⟩
  unfold Fairness.Keeps
  by_cases often : ∀ i, ∃ j, i ≤ j ∧ f.Takes k (σ j) (σ (j + 1))
  · exact .inr often
  obtain ⟨n, never⟩ := Classical.not_forall.mp often
  -- After the last service choose a position with as few predecessors as possible.
  let Position := fun (d : Nat) => ∃ i, ∃ xs ys : List Clause, n ≤ i ∧ q i = xs ++ k :: ys ∧ xs.length = d
  have least : ∀ b, Position b → ∃ d, Position d ∧ ∀ e, Position e → d ≤ e := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro here
      by_cases smaller : ∃ e, Position e ∧ e < b
      · obtain ⟨e, h, lt⟩ := smaller
        exact ih e lt h
      · refine ⟨b, here, fun e h => ?_⟩
        have : ¬ e < b := fun lt => smaller ⟨e, h, lt⟩
        omega
  obtain ⟨xs, ys, e⟩ := List.append_of_mem ((mem n k).mpr m)
  obtain ⟨d, ⟨i, xs, ys, le, eq, len⟩, low⟩ := least xs.length ⟨n, xs, ys, Nat.le_refl _, e, rfl⟩
  have waiting : ∀ j (a b : List Clause), i ≤ j → q j = a ++ k :: b → a.length = d →
      f.Disabled k (σ j) ∧ ∃ a' b' : List Clause, q (j + 1) = a' ++ k :: b' ∧ a'.length = d := by
    intro j a b ge eq len
    have wait : ¬ f.Takes k (σ j) (advance f (σ j) (a ++ k :: b)).1 := by
      rw [← eq]
      exact fun h => never ⟨j, by omega, h⟩
    obtain ⟨a', b', move, down, drop⟩ := advance_wait (answers _ (inv j) k m) a b wait
    rw [← eq] at move
    have := low a'.length ⟨j + 1, a', b', by omega, move, rfl⟩
    exact ⟨drop.resolve_left (by omega), a', b', move, by omega⟩
  have off : ∀ j, i ≤ j → f.Disabled k (σ j) := by
    intro j ge
    have after : ∀ t, ∃ a b : List Clause, q (i + t) = a ++ k :: b ∧ a.length = d := by
      intro t
      induction t with
      | zero => exact ⟨xs, ys, eq, len⟩
      | succ t ih =>
        obtain ⟨a, b, e, h⟩ := ih
        exact (waiting (i + t) a b (by omega) e h).2
    have here := after (j - i)
    rw [show i + (j - i) = j by omega] at here
    obtain ⟨a, b, e, h⟩ := here
    exact (waiting j a b ge e h).1
  refine .inl ?_
  split
  · exact fun j => ⟨max i j, by omega, off _ (by omega)⟩
  · exact ⟨i, off⟩

/-- Fair actions are total and every change they offer belongs to the model. This suffices for
a fair continuation from each state of the invariant, even when some clauses are strong. -/
theorem serves {p : Program} {f : Fairness} {I : V → Prop}
    (answers : ∀ v, I v → ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws)
    (part : ∀ v, I v → ∀ k ∈ f.clauses, ∀ w, f.Takes k v w → w ∈ p.edges v)
    (closed : ∀ v, I v → ∀ w ∈ p.edges v, I w) {v} (inside : I v) : Continues p f v :=
  servesOn (fun a b => b ∈ p.edges a) answers part closed inside

end F0.V11.Progress

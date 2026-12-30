import V11PastCert
import V11FairRefineCert

/-! Internal replay for a supplied deadline. No source reader or search policy. -/

namespace F0.V11.DeadlineReplay

/-- Keep the place of the trigger. The last offset can already be over budget,
so only offsets strictly before it have been checked individually. -/
theorem missed_at {p : Program} {j : JudgedP} {l : Loop V} {x : Miss} {k f g}
    (h : (Timed.within k f g).misses p j.reads l x = true) :
    f.still = true ∧ g.still = true ∧ p.Progresses l.run ∧
    f.Sat (fun i v => j.truth i v = .ok true) l.run x.at_ ∧
    ∀ i, changed l.run x.at_ i ≤ k →
      ¬ g.Sat (fun a v => j.truth a v = .ok true) l.run (x.at_ + i) := by
  simp only [Timed.misses, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, hg⟩, goes⟩, trigger⟩, before⟩, far⟩ := h
  have same : ∀ i v, j.reads i v = true ↔ j.truth i v = .ok true := fun _ _ => JudgedP.reads_iff
  refine ⟨hf, hg, goesOn_sound goes, (Form.now_sat same hf).mp trigger, ?_⟩
  intro i few goal
  have hit := (Form.now_sat same hg).mpr goal
  by_cases lt : i < x.far
  · have := List.all_eq_true.mp before i (List.mem_range.mpr lt)
    simp [hit] at this
  rcases Bool.or_eq_true _ _ |>.mp far with over | parked
  · have := Nat.blt_eq.mp over
    have := changed_mono (σ := l.run) (n := x.at_) (Nat.le_of_not_lt lt)
    omega
  · simp only [Bool.and_eq_true] at parked
    have := Nat.ble_eq.mp parked.1
    have := List.all_eq_true.mp parked.2 _ (l.run_late (n := x.at_ + i) (by omega))
    simp [hit] at this

/-- Look up the actual property. Its own misses check enforces both stillness
tests and progress. Fairness must also be defined off the cycle. -/
def replay (c : PastContext) (place : Occurrence) (history : List V) (l : Loop V) (x : Miss) : Bool :=
  match c.at_ place with
  | none => false
  | some j =>
    (match j.form with | .always _ => false | .within .. => true) &&
    decide (history = (List.range (x.at_ + x.far + 1)).map l.run) &&
    c.refutes j l x && l.states.all c.older.fairness.answered && c.older.fairly l

/-- Every obligation is about this lasso, including the suffix beyond the
supplied history and every traversal of the closing edge. -/
theorem replay_sound {c place history l x} (h : replay c place history l x = true) :
    history = (List.range (x.at_ + x.far + 1)).map l.run ∧
    (∀ n, c.older.fairness.Answers (l.run n)) ∧ c.older.fairness.Fair l.run ∧
    c.base.Progresses l.run ∧
    ∃ j ∈ c.judged, c.at_ place = some j ∧ j.at_ = place ∧ c.Refutes j l.run ∧
      ∃ k f g, j.form = .within k f g ∧ f.still = true ∧ g.still = true ∧
        f.Sat (fun i v => j.truth i v = .ok true) l.run x.at_ ∧
        ∀ i, changed l.run x.at_ i ≤ k →
          ¬ g.Sat (fun a v => j.truth a v = .ok true) l.run (x.at_ + i) := by
  unfold replay at h
  split at h
  · cases h
  rename_i j found
  obtain ⟨member, atPlace⟩ := PastContext.at_some found
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨deadline, trace⟩, bad⟩, answers⟩, fair⟩ := h
  have refuted := PastContext.refutes_sound bad
  simp only [PastContext.refutes, Bool.and_eq_true] at bad
  have missed := bad.2
  cases form : j.form with
  | always _ => simp [form] at deadline
  | within k f g =>
    rw [form] at missed
    obtain ⟨hf, hg, progress, trigger, absent⟩ := missed_at (j := j) missed
    exact ⟨trace, fun n => Fairness.answered_iff.mp (List.all_eq_true.mp answers _ (l.run_mem n)),
      (TemporalContext.fairly_sound fair).2, progress, j, member, found, atPlace, refuted,
      k, f, g, form, hf, hg, trigger, absent⟩

end F0.V11.DeadlineReplay

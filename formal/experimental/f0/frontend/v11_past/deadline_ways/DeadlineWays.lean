import V11PastCert
import V11FairRefineCert

/-!
# Fair continuations for deadlines

A fair loop can idle forever at a state with an enabled exit. Check progress
on the loop in the way itself. These certificates concern the unconstrained
program and a supplied judged property, without a source binding.
-/

namespace F0.V11.DeadlineWays

def Continues (c : TemporalContext) (v : V) : Prop :=
  ∃ σ, σ 0 = v ∧ c.base.Runs σ ∧ c.fairness.Fair σ ∧ c.base.Progresses σ

theorem Continues.before {c : TemporalContext} {v w} (h : Continues c w)
    (e : c.base.Moves v w) : Continues c v := by
  obtain ⟨σ, rfl, runs, fair, goes⟩ := h
  refine ⟨fun | 0 => v | n + 1 => σ n, rfl, fun | 0 => e | n + 1 => runs n, ?_, ?_⟩
  · exact (Fairness.fair_shift (n := 1) fun i => by rw [Nat.add_comm]).mpr fair
  · intro n
    obtain ⟨m, le, event⟩ := goes n
    exact ⟨m + 1, Nat.le_trans le (Nat.le_succ m), event⟩

/-- Keep the default legal successors of `leads`, including its strict rank check. -/
def leadsOn (c : TemporalContext) (ways : Map Way) (v : V) (x : Way) : Bool :=
  leads c ways v x && match x with
    | .loop l => goesOn c.base l
    | .step .. => true

def covers (c : TemporalContext) (all : Tree) (ways : Map Way) : Bool :=
  (all.every fun v => (ways.find v).isSome) &&
  ways.toList.all fun x => leadsOn c ways x.1 x.2

theorem covers_sound {c : TemporalContext} {all : Tree} {ways : Map Way}
    (ok : covers c all ways = true) : ∀ v, all.Mem v → Continues c v := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at ok
  suffices ∀ (n : Nat) (v : V) (x : Way), ways.find v = some x → x.left = n → Continues c v by
    intro v hv
    obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp (Tree.every_mem ok.1 hv)
    exact this _ v x found rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v x found rank
    have checked : leadsOn c ways v x = true := ok.2 _ (Map.mem_of_find found)
    cases x with
    | loop l =>
      simp only [leadsOn, leads, Bool.and_eq_true] at checked
      obtain ⟨⟨⟨stem, head⟩, fair⟩, goes⟩ := checked
      obtain ⟨runs, kept⟩ := TemporalContext.fairly_sound fair
      refine ⟨l.run, ?_, runs, kept, goesOn_sound goes⟩
      rw [Loop.run, List.isEmpty_iff.mp stem, ← same_iff.mp head]
      simp [Loop.after]
    | step m w =>
      have step := (Bool.and_eq_true _ _ |>.mp checked).1
      simp only [leads, Bool.and_eq_true] at step
      obtain ⟨edge, lower⟩ := step
      split at lower
      · rename_i y next
        have lt : y.left < m := Nat.blt_eq.mp lower
        change m = n at rank
        exact (ih y.left (rank ▸ lt) w y next rfl).before (.inr (mem_steps edge))
      · cases lower

/-- Coverage of reachability is supplied separately. A deadline certificate
cannot turn a failed atom or fairness query into a false predicate. -/
def positive (c : TemporalContext) (j : JudgedP) (all : Tree) (ways : Map Way) (d : Deadline) : Bool :=
  c.refined.steps.context.constraints.isEmpty && !c.base.starts.isEmpty &&
  all.every j.answered && all.every c.fairness.answered &&
  covers c all ways && j.form.kept c.base j.reads all (.due d)

/-- The way supplies non-vacuity. The independent deadline ranks cover *all*
progressing behaviors, including those that do not follow the chosen ways. -/
theorem positive_sound {c : TemporalContext} {j : JudgedP} {all : Tree} {ways d}
    (reached : ∀ v, Reached c.base v → all.Mem v)
    (ok : positive c j all ways d = true) :
    (∀ v, Reached c.base v → j.Answers v ∧ c.fairness.Answers v ∧ Continues c v) ∧
    (∃ σ, c.base.Behaves σ ∧ c.fairness.Fair σ ∧ c.base.Progresses σ ∧ j.Sat σ) ∧
    (∀ σ, c.base.Behaves σ → c.base.Progresses σ → j.Sat σ) := by
  simp only [positive, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨_, starts⟩, atoms⟩, actions⟩, covered⟩, due⟩ := ok
  have sat : ∀ σ, c.base.Behaves σ → c.base.Progresses σ → j.Sat σ := by
    intro σ b goes
    have same : ∀ i v, j.reads i v = true ↔ j.truth i v = .ok true := fun _ _ => JudgedP.reads_iff
    unfold JudgedP.Sat
    generalize j.form = f at due ⊢
    cases f with
    | always _ => cases due
    | within k p q =>
      simp only [Timed.kept, Bool.and_eq_true] at due
      obtain ⟨⟨hp, hq⟩, kept⟩ := due
      intro n trigger
      obtain ⟨i, few, goal⟩ := dues_sound kept reached b goes n ((Form.now_sat same hp).mpr trigger)
      exact ⟨i, few, (Form.now_sat same hq).mp goal⟩
  have cont := covers_sound covered
  refine ⟨fun v r => ⟨JudgedP.answered_iff.mp (Tree.every_mem atoms (reached v r)),
    Fairness.answered_iff.mp (Tree.every_mem actions (reached v r)), cont v (reached v r)⟩, ?_, sat⟩
  obtain ⟨v, start⟩ := List.exists_mem_of_ne_nil _ starts
  obtain ⟨σ, first, runs, fair, goes⟩ := cont v (reached v (.start start))
  have b : c.base.Behaves σ := ⟨first.symm ▸ start, runs⟩
  exact ⟨σ, b, fair, goes, sat σ b goes⟩

end F0.V11.DeadlineWays

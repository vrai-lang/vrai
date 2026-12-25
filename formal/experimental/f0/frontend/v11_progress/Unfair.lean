import Fair
import ProgressBind

/-!
# Without fairness both eventualities are false

A control. `controls.py` changes only the fairness of `coffee_can`, so that no clause makes a can of two white beans
move. The states and the steps are as safe as before, and `Proof` says so. The can stutters forever, that is a fair
behavior, and neither property holds. So there is no clause, invariant and rank to find, and no `Full` claim.
-/

set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Loads F0.V11.Progress SourceStatementV11

/-- No black bean and two white ones. -/
def two : V := .con 0 [.int 0, .int 2]

theorem two_starts : startsAt context.base.prog place [.at 0, .at 2] two = true := kernel_rfl%
theorem idle : (fairness.clauses.all fun k => match fairness.changes k two with | .ok [] => true | _ => false) = true :=
  kernel_rfl%

theorem forms : eventualities.map (·.form) = [.eventually (.atom 7),
    .and (.implies (.atom 4) (.eventually (.atom 7))) (.implies (.not (.atom 4)) (.eventually (.atom 8)))] := rfl
theorem not_ended : eventualities[0].truth 7 two = .ok false := kernel_rfl%
theorem even : eventualities[1].truth 4 two = .ok true := kernel_rfl%
theorem not_black : eventualities[1].truth 7 two = .ok false := kernel_rfl%

theorem disabled : ∀ k ∈ fairness.clauses, fairness.Disabled k two := by
  intro k m
  have h := List.all_eq_true.mp idle k m
  unfold Fairness.Disabled
  split at h
  · assumption
  · cases h

/-- **The stutter is a fair behavior on which nothing ever comes true, and the rule has no instance.** -/
theorem unfair : ∃ raw, BoundC graph model scope (startAt context raw) ∧
    asks graph model = some (fairness, eventualities) ∧
    ((startAt context raw).base.Behaves fun _ => two) ∧ (fairness.Fair fun _ => two) ∧
    (∀ j ∈ eventualities, ¬ j.Sat fun _ => two) ∧
    (∀ j ∈ eventualities, ¬ Holds (startAt context raw).base fairness j) ∧
    (∀ Q : V → Prop, ¬ Q two → ¬ ∃ k I rank, (∀ v ∈ (startAt context raw).base.starts, I v) ∧
      Ranked (startAt context raw).base fairness k I Q rank) ∧
    (∀ scope ks ps rs pending asked fs, ¬ ProgressStatementV11.Claim graph model scope ks ps rs pending asked fs) ∧
    ∀ ks ps rs pending asked out, ¬ TemporalStatementV11.Claim graph model .Full ks ps rs pending asked out := by
  obtain ⟨raw, ran, _, bound, _, _⟩ := covers hint around same_scope starts steps
  have start := start_of two_starts ran
  have behaves : (startAt context raw).base.Behaves fun _ => two := ⟨start, fun _ => .inl rfl⟩
  have fair : fairness.Fair fun _ => two := by
    intro k m
    refine .inl ?_
    split
    · exact fun n => ⟨n, Nat.le_refl _, disabled k m⟩
    · exact ⟨0, fun _ _ => disabled k m⟩
  have fails : ∀ j ∈ eventualities, ¬ j.Sat fun _ => two := by
    have all : eventualities = [eventualities[0], eventualities[1]] := rfl
    rw [all]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · intro s
      unfold JudgedT.Sat at s
      rw [show eventualities[0].form = .eventually (.atom 7) from rfl] at s
      obtain ⟨_, _, h⟩ := s
      cases not_ended.symm.trans h
    · intro s
      unfold JudgedT.Sat at s
      rw [show eventualities[1].form = .and (.implies (.atom 4) (.eventually (.atom 7)))
        (.implies (.not (.atom 4)) (.eventually (.atom 8))) from rfl] at s
      obtain ⟨_, _, h⟩ := s.1 even
      cases not_black.symm.trans h
  have first : eventualities[0] ∈ eventualities := List.getElem_mem _
  obtain ⟨never, open_⟩ := withheld bound asked_ok first behaves fair (fails _ first)
  exact ⟨raw, bound, asked_ok, behaves, fair, fails, fun j m h => fails j m (h.sat _ behaves fair),
    fun Q no => refused (idle_refutes disabled start no), never, open_ (Nat.le_refl 2)⟩

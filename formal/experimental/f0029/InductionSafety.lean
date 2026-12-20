import InductionBase
import InductionProgress
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false
-- The shared normalization set covers different connectives on each input.
set_option linter.unusedSimpArgs false

-- The arithmetic generator retains the checked evaluation in the
-- source equations. Expose a comparison only with all success conditions.
macro "numeric_facts" : tactic => `(tactic| (
  try simp only [IntExpr.equal_ok, IntExpr.less_ok, IntExpr.value, IntExpr.valid,
    not_ok, and_true, and_false_ok, both_true, both_false_ok,
    or_true_ok, or_false_ok, imp_true_ok, imp_false_ok,
    Bool.not_true, Bool.not_false, Bool.not_eq_true', Bool.not_eq_false',
    Bool.false_eq_true, ite_true, ite_false, EvalRes.ok.injEq, Val.bool.injEq,
    decide_eq_true_eq, decide_eq_false_iff_not, true_and, _root_.and_true] at *))

macro "prove_numeric" : tactic => `(tactic| (
  simp only [dom, inv, int_mem_range, Val.int.injEq, decide_eq_true_eq, Bool.and_eq_true] at *
  numeric_facts
  all_goals try simp only [fits] at *
  all_goals first | omega | (try simp_all; all_goals try omega)))

theorem splitOr {a b : Prop} (h : ¬ a → b) : a ∨ b := by
  by_cases ha : a
  · exact .inl ha
  · exact .inr (h ha)

run_cmd do
  let (code,count) ← Lean.ofExcept (Columns.actions true checked)
  Lean.logInfo m!"{count} instantiated returns"
  Columns.elaborate code

theorem provided (v : Val) : can ([v],false) := by simp [can]

-- If progress is required, try an unguarded return, then a dichotomy
-- between a carrier choice and a draw from a set containing its first atom.
macro "seek_progress" : tactic => `(tactic| (
  intro x h p
  change can _
  rw [advance_eq]
  simp only [canEither, canGuard, canReturn, canCollect, cannot, mem_sortVals, pairR_ok,
    pushOk, finishOk, negateOk, Bool.not_eq_true, decide_eq_false_iff_not, _root_.and_true,
    or_false, true_or, or_true]
  all_goals
    apply splitOr
    intro disabled
    refine ⟨.atom 0, ?_, ?_⟩
    · simp at disabled
      first | assumption | exact disabled.1
    · simp [canEither,canGuard,canReturn,canCollect,cannot,provided,pushOk,finishOk,pairR_ok]))

theorem live : checked.source.frame.header.deadlock = true →
    ∀ x, dom x → inv x → (checked.source.successors (encode x)).1 ≠ [] := by
  first
  | exact False.elim ∘ (by decide +kernel : checked.source.frame.header.deadlock ≠ true)
  | (intro _ x h p
     apply can_of_enabled (advance_total x h p)
     rw [advance_eq]
     repeat (apply (enabledEither _ _).mpr; left)
     apply emptyDraw
     simp [enabledEither, enabledReturn])
  | (intro _ x h p
     apply can_of_enabled (advance_total x h p)
     rw [advance_eq]
     simp only [enabledEither, enabledGuard, enabledReturn, disabledEmpty, negateOk,
       enabledCollect, mem_sortVals, existsDraw, bothOk, Bool.and_eq_true,
       _root_.and_true, or_true, true_or, or_false]
     all_goals solve
     | simp <;> exact Classical.em _
     -- Use the invariant to discharge nonempty draws. If all ordinary
     -- guards are blocked, valid tags force the stuttering guard.
     | revert p
       simp only [inv, and_imp, decide_eq_true_eq]
       intros
       try simp only [*, not_false_eq_true, _root_.and_true]
       apply Classical.byContradiction
       intro blocked
       revert blocked
       simp only [not_or, and_imp]
       intros
       simp_all [dom])
  | intro; seek_progress

theorem safe : Safety checked cols.rep := cols.safety advance_total live

#print axioms safe
run_cmd audit ``safe
end F0029.Induction.Run

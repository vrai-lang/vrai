import F0Input
import SemVerdict

/- Independent finite comparisons and discriminators. No import of the induction proof. -/
namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192

#time theorem finite_direct : checkSafe (graph .direct) "probe" [row 0, row 2] = true := by
  decide +kernel
#time theorem finite_methods : checkSafe (graph .methods) "probe" [row 0, row 2] = true := by
  decide +kernel

-- Compare the ordered raw candidates, including multiplicity and fault flag.
private def emits (c : Ctx) (x : Int) (out : List Val) (fault : Bool) : Bool :=
  match step c (row x) with
  | .done ws f => decide (ws = out ∧ f = fault)
  | .gap _ => false

theorem same_cycle (s : Shape) :
    (match load (graph s) "probe" with
    | .ready c starts => decide (starts = [row 0]) &&
        emits c 0 [row 2] false && emits c 2 [row 0] false
    | _ => false) = true := by
  cases s <;> decide +kernel

-- At x = 2 the only action computes 2 + INT64_MAX. All predicates
-- still hold. checkViolation consumes the actual trace in reverse.
theorem overflow (s : Shape) :
    checkSafe (graph s .overflow) "probe" [row 0, row 2] = false ∧
    checkViolation (graph s .overflow) "probe" [row 2, row 0] .stepFault = true ∧
    (match load (graph s .overflow) "probe" with
    | .ready c _ => emits c 2 [] true &&
        decide (preds c (row 2) = List.replicate 3 (.verdict .holds))
    | _ => false) = true := by
  cases s <;> decide +kernel

-- A refutation of preservation, never a reachable violation. Prove
-- unreachability from the step relation alone, without deciding safety.
private def unresolved (c : Ctx) (starts : List Val) : Prop :=
  let P := fun v => preds c v = [.verdict .holds, .verdict .holds]
  ¬ Reachable c starts (row 1) ∧
    diagnose c (row 1) = .ok none ∧ Follows c (row 1) (row 3) ∧
    diagnose c (row 3) = .ok (some (.predicateFalse 1)) ∧
    ¬ (∀ v, P v → ∀ w, Follows c v w → P w)

private theorem weak_case (g : Surface.Graph) (ok : (loaded g).isSome)
    (observed :
      let p := ((loaded g).get ok).val
      p.2 = [row 0] ∧ successors p.1 (row 0) = [row 2] ∧ successors p.1 (row 2) = [row 0] ∧
      preds p.1 (row 1) = [.verdict .holds, .verdict .holds] ∧
      diagnose p.1 (row 1) = .ok none ∧ successors p.1 (row 1) = [row 3] ∧
      preds p.1 (row 3) = [.verdict .holds, .verdict .fails] ∧
      diagnose p.1 (row 3) = .ok (some (.predicateFalse 1))) :
    ∃ c starts, load g "probe" = .ready c starts ∧ unresolved c starts := by
  obtain ⟨init, up, down, good, clean, step13, bad, failure⟩ := observed
  have edge : Follows ((loaded g).get ok).val.1 (row 1) (row 3) := by
    simp only [Follows, step13, List.mem_singleton]
  refine ⟨_, _, ((loaded g).get ok).property, ?_, clean, edge, failure, ?_⟩
  · intro h
    have mem := reachable_mem (S := [row 0, row 2]) (by simp [init]) (by
      intro v hv w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp [up] at hw
        simp [hw]
      · simp [down] at hw
        simp [hw]) h
    exact (by decide : row 1 ∉ [row 0, row 2]) mem
  · intro preserves
    cases bad.symm.trans (preserves _ good _ edge)

theorem weak_unresolved (s : Shape) :
    (∃ c starts, load (graph s .weak) "probe" = .ready c starts ∧ unresolved c starts) ∧
    checkViolation (graph s .weak) "probe" [row 3, row 1] (.predicateFalse 1) = false := by
  cases s <;> constructor
  all_goals first | (apply weak_case _ (by decide +kernel); decide +kernel) | decide +kernel

#print axioms finite_direct
#print axioms finite_methods
#print axioms same_cycle
#print axioms overflow
#print axioms weak_unresolved
end F0

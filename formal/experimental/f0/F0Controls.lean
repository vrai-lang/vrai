import F0Discharge
import SemCheck

namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Pin the obstruction to the program actually read, including its open
-- source equations. A refusal or a timeout cannot satisfy this control.
def Refuted (g : Surface.Graph) (failure : Program → Prop) :=
  ∃ p c starts, read g = some p ∧ load g "probe" = .ready c starts ∧
    Corresponds c starts p ∧ failure p ∧ ¬ Obligations p

private theorem refute {g : Surface.Graph} {failure : Program → Prop}
    (ok : (loaded g).isSome) (parsed : (read g).isSome)
    (bridge : Corresponds ((loaded g).get ok).val.1
      ((loaded g).get ok).val.2 ((read g).get parsed))
    (bad : failure ((read g).get parsed))
    (reject : ∀ p, failure p → ¬ Obligations p) : Refuted g failure :=
  ⟨_,_,_, (Option.some_get parsed).symm, ((loaded g).get ok).property,
    bridge, bad, reject _ bad⟩

def weakAtOne (p : Program) :=
  invariant 1 p.tests ∧ 1 ≠ p.pivot ∧ p.no.value 1 = 3 ∧ ¬ invariant 3 p.tests

def faultAtTwo (p : Program) :=
  invariant 2 p.tests ∧ 2 = p.pivot ∧ ¬ defined (p.yes.value 2) ∧
    Preserves p (· = p.pivot) p.yes

private theorem weakReject (p : Program) (h : weakAtOne p) (o : Obligations p) : False :=
  h.2.2.2 (h.2.2.1 ▸ o.noPreserved 1 h.1 h.2.1 (by rw [h.2.2.1]; exact ⟨by decide, by decide⟩))

private theorem faultReject (p : Program) (h : faultAtTwo p) (o : Obligations p) : False :=
  h.2.2.1 (o.yesDefined 2 h.1 h.2.1)

-- Reuse the stronger graph's extracted arithmetic proof for the *weak*
-- dynamics only. No predicate correspondence with that graph is assumed.
private theorem excluded {c starts p} (d : Dynamics c starts p) (o : Obligations p)
    (skip : ¬ invariant 1 p.tests) : ¬ Reachable c starts (row 1) := by
  have all {v} (h : Reachable c starts v) : ∃ x, v = row x ∧ invariant x p.tests := by
    induction h with
    | start h =>
      rw [d.init, List.mem_singleton] at h
      exact ⟨_,h,o.initial⟩
    | step _ edge ih =>
      obtain ⟨x,rfl,hx⟩ := ih
      obtain ⟨y,eq,hy⟩ := transition d o hx
      simp only [Follows, successors, eq, dedup, List.filter_nil, List.mem_singleton] at edge
      exact ⟨_,edge,hy⟩
  intro h
  obtain ⟨x,e,hx⟩ := all h
  cases e
  exact skip hx

private theorem absent (s : Shape) (ok : (loaded (graph s .weak)).isSome)
    (parsed : (read (graph s)).isSome)
    (d : Dynamics ((loaded (graph s .weak)).get ok).val.1
      ((loaded (graph s .weak)).get ok).val.2 ((read (graph s)).get parsed))
    (o : Obligations ((read (graph s)).get parsed))
    (skip : ¬ invariant 1 ((read (graph s)).get parsed).tests) :
    ∃ c starts, load (graph s .weak) "probe" = .ready c starts ∧ ¬ Reachable c starts (row 1) :=
  ⟨_,_, ((loaded (graph s .weak)).get ok).property, excluded d o skip⟩

theorem weak_unresolved (s : Shape) :
    Refuted (graph s .weak) weakAtOne ∧
    (∃ c starts, load (graph s .weak) "probe" = .ready c starts ∧ ¬ Reachable c starts (row 1)) ∧
    (match load (graph s .weak) "probe" with
     | .ready c _ => decide (diagnose c (row 1) = .ok none ∧
         successors c (row 1) = [row 3] ∧ diagnose c (row 3) = .ok (some (.predicateFalse 1)))
     | _ => false) = true ∧
    checkViolation (graph s .weak) "probe" [row 3, row 1] (.predicateFalse 1) = false := by
  refine ⟨?_,?_,?_,?_⟩
  · cases s <;> apply refute (by decide +kernel) (by decide +kernel)
      (by check_bridge) _ weakReject <;>
      normalize_program <;> simp [weakAtOne, invariant, Test.holds, Write.value]
  · cases s <;> exact absent _ (by decide +kernel) (by decide +kernel)
      (by check_dynamics) (by discharge_scalar) (by intro h; exact h.2.2.1 rfl)
  all_goals cases s <;> decide +kernel

theorem overflow (s : Shape) :
    Refuted (graph s .overflow) faultAtTwo ∧
    (match load (graph s .overflow) "probe" with
     | .ready c _ => decide (preds c (row 2) = List.replicate 3 (.verdict .holds))
     | _ => false) = true ∧
    Violation (graph s .overflow) "probe" [row 2, row 0] .stepFault := by
  constructor
  · cases s <;> apply refute (by decide +kernel) (by decide +kernel)
      (by check_bridge) _ faultReject <;>
      normalize_program <;>
      simp [faultAtTwo, Preserves, invariant, Test.holds, Write.value, defined, maxI64] <;>
      intros <;> omega
  · constructor
    · cases s <;> decide +kernel
    apply checkViolation_sound
    cases s <;> decide +kernel

theorem invalid_start :
    Refuted (graph .direct .badStart) (fun p => ¬ invariant p.start p.tests) := by
  apply refute (by decide +kernel) (by decide +kernel) (by check_bridge) _
    (fun _ h o => h o.initial)
  intro h
  exact h.2.2.1 rfl

theorem refusals :
    (loaded (graph .direct .unsupported)).isSome = true ∧
    (read (graph .direct .unsupported)).isSome = false ∧
    load (graph .direct .separate) "probe" = .gap (.frame "model entry") ∧
    (read (graph .direct .separate)).isSome = false := by
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

end F0

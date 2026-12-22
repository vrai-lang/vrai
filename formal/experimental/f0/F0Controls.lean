import F0Discharge
import SemCheck

namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Pin the obstruction to the program actually read, including its open
-- source equations. A refusal or a timeout cannot satisfy this control.
def Refuted (g : Surface.Graph) (failure : Program → Prop)
    (candidate : Option (List Test) := none) :=
  ∃ p c starts, read g "probe" candidate = some p ∧ load g "probe" = .ready c starts ∧
    Corresponds c starts p ∧ failure p ∧ ¬ Obligations p

private theorem refute {g : Surface.Graph} {failure : Program → Prop}
    {candidate : Option (List Test)}
    (ok : (loaded g).isSome) (parsed : (read g "probe" candidate).isSome)
    (bridge : Corresponds ((loaded g).get ok).val.1
      ((loaded g).get ok).val.2 ((read g "probe" candidate).get parsed))
    (bad : failure ((read g "probe" candidate).get parsed))
    (reject : ∀ p, failure p → ¬ Obligations p) : Refuted g failure candidate :=
  ⟨_,_,_, (Option.some_get parsed).symm, ((loaded g).get ok).property,
    bridge, bad, reject _ bad⟩

def weakAtOne (p : Program) :=
  invariant 1 p.candidate ∧ (p.action.select 1).valid 1 ∧
    (p.action.select 1).value 1 = 3 ∧ ¬ invariant 3 p.candidate

def faultAtTwo (p : Program) :=
  invariant 2 p.candidate ∧ ¬ (p.action.select 2).valid 2 ∧
    (∀ x, invariant x p.candidate → (p.action.select x).valid x →
      invariant ((p.action.select x).value x) p.candidate)

private theorem weakReject (p : Program) (h : weakAtOne p) (o : Obligations p) : False :=
  h.2.2.2 (h.2.2.1 ▸ o.preserve 1 h.1 h.2.1)

private theorem faultReject (p : Program) (h : faultAtTwo p) (o : Obligations p) : False :=
  h.2.1 (o.arithmetic 2 h.1)

-- The extra negative even prestate steps to zero. Closure succeeds, but
-- this candidate fails to imply the requested lower bound at -2.
def tooWide : List Test := [.bounds (-2) 2, .omit (-1), .omit 1]

def missesLower (p : Program) :=
  Closed p ∧ invariant (-2) p.candidate ∧ ¬ invariant (-2) p.requested

theorem failed_implication :
    Refuted (graph .direct .weak) missesLower (some tooWide) := by
  apply refute (by decide +kernel) (by decide +kernel) (by check_bridge) _
    (fun _ h o => h.2.2 (o.implies (-2) h.2.1))
  normalize_program
  constructor
  · prove_closure
  · solve_scalar

-- Reuse the stronger graph's extracted arithmetic proof for the *weak*
-- dynamics only. No predicate correspondence with that graph is assumed.
private theorem excluded {c starts p} (d : Dynamics c starts p) (o : Obligations p)
    (skip : ¬ invariant 1 p.candidate) : ¬ Reachable c starts (row 1) := by
  have all {v} (h : Reachable c starts v) : ∃ x, v = row x ∧ invariant x p.candidate := by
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
    (skip : ¬ invariant 1 ((read (graph s)).get parsed).candidate) :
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
      normalize_program <;>
      simp [weakAtOne, invariant, Test.holds, Action.select, Write.valid, Write.value,
        defined, minI64, maxI64]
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
      unfold faultAtTwo <;> refine ⟨?_, ?_, ?_⟩
    all_goals first | solve_scalar | simp [invariant, Test.holds, Action.select, Write.valid,
      Write.value, defined, maxI64]
  · constructor
    · cases s <;> decide +kernel
    apply checkViolation_sound
    cases s <;> decide +kernel

theorem invalid_start :
    Refuted (graph .direct .badStart) (fun p => ¬ invariant p.start p.candidate) := by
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

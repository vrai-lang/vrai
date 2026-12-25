import StockConservation
import StockLoss
import LostUnit

namespace Stock.Family
open SourceSem Ledger InductiveFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Endpoint results are applications of the universal proofs.
theorem endpoints :
    ViewSafe (family 0 true) "conserved" ∧ ViewSafe (family maxI64 true) "conserved" ∧
    checkViolation (op 1 false) "conserved" (lossTrace 1) (.predicateFalse 0) = true ∧
    checkViolation (op maxI64 false) "conserved" (lossTrace maxI64) (.predicateFalse 0) = true :=
  ⟨(conservation 0 (by decide) (by decide)).1,
    (conservation maxI64 (by decide) (by decide)).1,
    replay 1 (by decide) (by decide), replay maxI64 (by decide) (by decide)⟩

theorem bounds :
    load (op (-1) true) "conserved" = .stop (.assumptionFalse 0) ∧
    load (op (maxI64 + 1) true) "conserved" =
      .gap (.construct "literal" (exprSpan seed.ctx.frame.consts[0].2.2)) :=
  ⟨rfl,rfl⟩

-- With no stock neither action can start. Disabling credit is unobservable.
theorem zero :
    ViewSafe (family 0 false) "conserved" ∧
    checkViolation (op 0 false) "conserved" (lossTrace 0) (.predicateFalse 0) = false := by
  refine ⟨⟨_,annotation 0 false,?_⟩,rfl⟩
  apply F0.safe (binding 0 false (by decide) (by decide)) (fun v => v = row ⟨0,0⟩)
  · exact fun _ h => List.mem_singleton.mp h
  · rintro _ rfl w edge
    change w ∈ ([] : List Val) at edge
    contradiction
  · rintro _ rfl
    rfl

-- The same trace cannot pass on any credited instance. Its final edge
-- would contradict the invariant on reachable states.
theorem credited_rejects (n : Int) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    checkViolation (op n true) "conserved" (lossTrace n) (.predicateFalse 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have bad := checkViolation_sound h
  unfold Violation at bad
  rw [binding n true lo hi] at bad
  obtain ⟨⟨⟨initial,first⟩,second⟩,_,_⟩ := bad
  obtain ⟨s,eq,_,total,_⟩ := (conservation n lo hi).2 _
    (.step (.step (.start initial) first) second)
  simp [row] at eq
  omega

theorem concrete_trace : lossTrace 2 = LostUnit.trace := rfl

end Stock.Family

import LedgerPilot
import SemCheck

namespace Ledger
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def lost : Surface.Graph := ledger_graph% "lost.json"
def overflow : Surface.Graph := ledger_graph% "overflow.json"
def weak : Candidate := ⟨2, none, some 0⟩

-- A failed read, a timeout or a missing source equation cannot pass a control.
def Refuted (g : Surface.Graph) (i : Candidate) (witness : Program → Prop) :=
  ∃ p c starts, read g i = some p ∧ load g "conserved" = .ready c starts ∧
    Corresponds c starts p ∧ witness p ∧ ¬ Obligations p

private theorem refute {g : Surface.Graph} {i : Candidate} {witness : Program → Prop}
    (ok : (F0.loaded g "conserved").isSome) (hit : (read g i).isSome)
    (d : Corresponds ((F0.loaded g "conserved").get ok).val.1
      ((F0.loaded g "conserved").get ok).val.2 ((read g i).get hit))
    (bad : witness ((read g i).get hit))
    (reject : ∀ p, witness p → ¬ Obligations p) : Refuted g i witness :=
  ⟨_,_,_, (Option.some_get hit).symm, ((F0.loaded g "conserved").get ok).property,
    d, bad, reject _ bad⟩

def lostCredit (p : Program) :=
  p.candidate.holds ⟨1,1⟩ ∧ (p.cancel.update ⟨1,1⟩).valid ∧
    ¬ p.candidate.holds (p.cancel.update ⟨1,1⟩)

theorem lost_control :
    Refuted lost (strengthening 2) lostCredit ∧
    Violation lost "conserved" [row ⟨1,0⟩, row ⟨1,1⟩, row ⟨2,0⟩] (.predicateFalse 0) := by
  constructor
  · apply refute (by decide +kernel) (by decide +kernel) (by ledger_bridge) _
      (fun _ h o => h.2.2 (o.cancelPreserved ⟨1,1⟩ h.1 (by decide) h.2.1))
    normalize_program
    unfold lostCredit
    ledger_arithmetic
  · exact checkViolation_sound (by decide +kernel)

def cancelFault (p : Program) :=
  p.candidate.holds ⟨1,1⟩ ∧ ¬ (p.cancel.update ⟨1,1⟩).valid ∧
    Preserves p p.cancel Counts.held

-- The successful reserve candidate must not mask the cancel fault.
theorem overflow_control :
    Refuted overflow (strengthening 2) cancelFault ∧
    (match load overflow "conserved" with
     | .ready c _ => decide (step c (row ⟨1,1⟩) = .done [row ⟨0,2⟩] true ∧
         preds c (row ⟨1,1⟩) = [.verdict .holds, .verdict .holds])
     | _ => false) = true ∧
    Violation overflow "conserved" [row ⟨1,1⟩, row ⟨2,0⟩] .stepFault := by
  refine ⟨?_, by decide +kernel, checkViolation_sound (by decide +kernel)⟩
  apply refute (by decide +kernel) (by decide +kernel) (by ledger_bridge) _
    (fun _ h o => h.2.1 (o.cancelDefined ⟨1,1⟩ h.1 (by decide)))
  normalize_program
  unfold cancelFault
  refine ⟨?_,?_,?_⟩ <;> ledger_arithmetic

def capacityGap (p : Program) :=
  Closed p ∧ p.candidate.holds ⟨-1,3⟩ ∧ ¬ (3 ≤ p.limit)

-- Closure alone admits (-1,3). This is a failed implication on the same
-- source graph proved safe by small_safe, not a reachable violation.
theorem weak_control : Refuted small weak capacityGap ∧ Safe small "conserved" := by
  refine ⟨?_, small_safe⟩
  apply refute (by decide +kernel) (by decide +kernel) (by ledger_bridge) _
    (fun _ h o => h.2.2 (o.capacity ⟨-1,3⟩ h.2.1))
  normalize_program
  constructor
  · ledger_closure
  · ledger_arithmetic

end Ledger

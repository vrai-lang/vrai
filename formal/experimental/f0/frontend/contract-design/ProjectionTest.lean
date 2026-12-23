import Proof149
import SourceAdapters
import B0V1Inventory
import Lean.Util.CollectAxioms

-- Integration fixture from the induction census. Only the test imports
-- a model. Neither the statement nor the proof adapters do.
namespace ProjectionTest
open SourceDraft Proof149
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem projected : Claim subject "ordinary" (.Projected ("properties",3) []) [] [] .safe := by
  exact fromCanonical bound (by decide +kernel) rfl (by intro h; cases h)
    (List.cons_ne_nil _ _) rfl safe

theorem fixedScope {s} (h : Claim subject "ordinary" s [] [] .safe) :
    s.omitted = [("properties",3)] := by
  obtain ⟨a,ha,_,ea,_⟩ := h
  obtain ⟨b,hb,_,eb,_⟩ := projected
  rw [ha] at hb
  cases hb
  exact ea.trans eb.symm

theorem rejectFull : ¬ Claim subject "ordinary" .Full [] [] .safe := by
  intro h
  cases fixedScope h

theorem rejectShift : ¬ Claim subject "ordinary" (.Projected ("properties",2) []) [] [] .safe := by
  intro h
  cases fixedScope h

end ProjectionTest

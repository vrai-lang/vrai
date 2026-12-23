import Model149
import SourceAdapters
import B0V1Inventory
import Lean.Util.CollectAxioms

-- Integration fixture from the induction census. Only the test imports
-- a model. Neither the statement nor the proof adapters do.
namespace ProjectionTest
open SourceDraft Model149
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem projected : Claim subject "ordinary" (.Projected ("properties",3) []) [] [] .safe := by
  let p := (F0.Loading.prepare subject "ordinary").toOption.get (by decide +kernel)
  let d := (SemSystemV2.lower p.view.graph "ordinary").get (by decide +kernel)
  let init := (F0.loaded d "ordinary").get (by decide +kernel)
  refine fromGraph (p := p) (d := d) (c := init.val.1) (xs := init.val.2)
    rfl rfl (by decide +kernel) rfl (by intro h; cases h) rfl init.property ?_ rfl ?_
  · exact List.cons_ne_nil _ _
  · obtain ⟨q,hr,safe⟩ := censusSafe
    have eq : Frontend.Integrated.read subject "ordinary" = .ok p.view := rfl
    rw [eq] at hr
    cases hr
    exact safe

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

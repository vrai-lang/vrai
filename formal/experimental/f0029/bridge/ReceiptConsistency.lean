import ReceiptBoundary
import ReceiptRealized

namespace F0029.Bridge
open Induction.Run RustSearch Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Any future matching receipt must concern the same production model
    at this size. The independent family theorem rules out a violation.
    This does not construct a Rust run or assume a particular cover size. -/
theorem consistent {p r} (m : AtAnchor p) (v : Established p r) :
    (∃ entries, r = .closure entries) ∧
    ∃ s t, FiniteAt target call.options p r s ∧
      Tr.accept p.graph p.id.model = .ok t ∧
      t.meaning.model = Generated.candidate header.labels.length := by
  obtain ⟨s,h⟩ := (joint m v).1
  constructor
  · have verdict := h.production
    cases r with
    | closure k => exact ⟨k,rfl⟩
    | invariant name occurrence slot states =>
      obtain ⟨a,ok,_,safe⟩ := Generated.originalVerdict
      obtain ⟨b,other,_,unsafeModel⟩ := verdict
      obtain rfl := Except.ok.inj (ok.symm.trans other)
      exact False.elim (unsafeModel safe)
  · obtain ⟨t,ok,eq⟩ := Generated.realized header.labels.length (of_decide_eq_true (by kernel_rfl))
    rw [original,originalExport.1] at ok
    exact ⟨s,t,h,by rw [h.packet.graph,h.packet.model]; exact ok,eq⟩

#print axioms consistent
run_cmd Induction.audit ``consistent
end F0029.Bridge

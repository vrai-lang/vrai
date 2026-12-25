import RustSearchReceipt
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Verify

/- Optional consumer. Keep the production reading's extra dependencies
   outside both the verifier and the #581 projection. -/
namespace F0029.RustSearch
open Pipeline Pipeline.Surface

set_option Elab.async false

/-- The selected finite anchor only. The named replay is retained in
    Projects even when a consumer needs just the production verdict. -/
theorem ReceiptFor.production {p r s} (h : ReceiptFor p r s) :
    match (generalizing := false) r with
    | .closure _ => ElabSafe (Tr.Frontend.tr p.graph) p.id.model
    | .invariant .. | .deadlock .. => ElabUnsafe (Tr.Frontend.tr p.graph) p.id.model := by
  obtain ⟨a, _, checked, _⟩ := h.checked
  have plain := a.restrictions.2
  have fe := Tr.tr_meaning_of_accept a.accepted
  generalize p.answer = answer at checked
  cases checked with
  | closure _ _ _ _ _ _ safe _ _ _ _ _ _ =>
    exact ⟨_, fe, plain, (safeC_iff_safe plain).mp safe⟩
  | deadlock _ _ _ _ _ unsafeModel _ _ _ _ _ _ =>
    exact ⟨_, fe, plain, fun safe => unsafeModel ((safeC_iff_safe plain).mpr safe)⟩
  | invariant _ _ _ _ _ _ _ _ fail _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, unsafeModel⟩ := fail
    exact ⟨_, fe, plain, fun safe => unsafeModel ((safeC_iff_safe plain).mpr safe)⟩

#print axioms ReceiptFor.production
end F0029.RustSearch

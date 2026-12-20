import ReadBackReceipt
import RustSearchReading

namespace F0029.RustSearch.ReadBack
open Pipeline Pipeline.Surface

theorem RoutedReceipt.production {p sites r s} (h : RoutedReceipt p sites r s) :
    match (generalizing := false) r with
    | .closure _ => ElabSafe (Tr.Frontend.tr p.graph) p.id.model
    | .invariant .. => ElabUnsafe (Tr.Frontend.tr p.graph) p.id.model := by
  cases sites with
  | none =>
    change dispatch p = some .plain ∧ ReceiptFor p r s at h
    exact h.2.production
  | some x =>
    change KeyedReceipt p x r s at h
    obtain ⟨_, ⟨a⟩, c⟩ := h.checked
    have fe := Tr.tr_meaning_of_accept a.translation.accepted
    have plain := a.plainCore
    rw [← a.translation.same] at plain
    generalize p.answer = ans at c
    generalize s.claim = claim at c
    cases c with
    | closure ok =>
      refine ⟨_, fe, plain, (safeC_iff_safe plain).mp ?_⟩
      rw [a.translation.same]
      exact ok.production
    | violation bad =>
      refine ⟨_, fe, plain, fun safe => bad.production.2.2.2 ?_⟩
      rw [← a.translation.same]
      exact (safeC_iff_safe plain).mpr safe

end F0029.RustSearch.ReadBack

import ReadBackContract

namespace F0029.RustSearch.ReadBack
open Pipeline SourceSem.Outcome

set_option Elab.async false

theorem KeyedReceipt.engine {p sites r s} (h : KeyedReceipt p sites r s) :
    s.binding.mode = .engineLinked := by
  obtain ⟨_, ⟨a⟩, _⟩ := h.checked
  exact a.projection.engine

theorem KeyedReceipt.accepted {p sites r s} (h : KeyedReceipt p sites r s) :
    s.accepts limits p.graph p.call (evidence p.graph p.id.model s.binding) = true := by
  obtain ⟨_, ⟨a⟩, c⟩ := h.checked
  generalize p.answer = ans at c
  generalize hs : s.claim = claim at c
  cases c with
  | closure ok =>
    simp [Scope.Receipt.accepts, a.projection.original, hs, evidence, a.agrees, ok.source]
  | violation bad =>
    simp [Scope.Receipt.accepts, a.projection.original, hs, bad.read,
      evidence, a.agrees, ofPhysical, bad.source]

/-- Both proofs use the caller's original graph. The second conclusion
    is obtained from transfer, independently of checkSafe. -/
theorem KeyedReceipt.both {p sites n s} (h : KeyedReceipt p sites (.closure n) s) :
    (∃ ss, s.claim = .closure ss ∧ SourceSem.checkSafe p.graph p.id.model ss = true) ∧
    SourceSem.Safe p.graph p.id.model := by
  obtain ⟨_, _, c⟩ := h.checked
  generalize p.answer = ans at c
  generalize hs : s.claim = claim at c
  cases c with
  | closure ok => exact ⟨⟨_, rfl, ok.source⟩, ok.substitution.safe⟩

theorem KeyedReceipt.result_eq {p sites r t s u} (h : KeyedReceipt p sites r s)
    (k : KeyedReceipt p sites t u) : r = t := by
  obtain ⟨_, _, c⟩ := h.checked
  obtain ⟨_, _, e⟩ := k.checked
  generalize p.answer = ans at c e
  generalize s.claim = x at c
  generalize u.claim = y at e
  cases c <;> cases e <;> rfl

theorem KeyedReceipt.disjoint {p sites r s} (h : KeyedReceipt p sites r s) :
    dispatch p ≠ some .plain ∧ ¬ Nonempty (Links p) := by
  obtain ⟨_, ⟨a⟩, _⟩ := h.checked
  exact ⟨by rw [a.selection]; simp, a.translation.agreement.recorded.excludes_links⟩

/-- Candidate statement for the single installed gate. The optional
    declaration sites are packet data, never a retry policy. -/
def Verified (p : Packet) (sites : Option Keyed.ExtraSites) (r : Result) : Prop :=
  match sites with
  | none => dispatch p = some .plain ∧ Established p r
  | some x => ∃ s, KeyedReceipt p x r s

def RoutedReceipt (p : Packet) (sites : Option Keyed.ExtraSites) (r : Result)
    (s : _root_.Scope.Receipt SourceSem.Val) : Prop :=
  match sites with
  | none => dispatch p = some .plain ∧ ReceiptFor p r s
  | some x => KeyedReceipt p x r s

theorem Verified.receipt {p sites r} (h : Verified p sites r) :
    ∃ s, RoutedReceipt p sites r s := by
  cases sites with
  | some => exact h
  | none =>
    change dispatch p = some .plain ∧ Established p r at h
    obtain ⟨s, hs⟩ := h.2.receipt
    exact ⟨s, h.1, hs⟩

theorem verified_plain {p r} (picked : route p.graph p.id.model = some .plain) :
    Verified p none r ↔ Established p r := preserve picked

theorem verified_restrictions {p r} (h : Verified p none r) :
    (∃ s, ReceiptFor p r s) ∧
    ∃ a : Links p, Evidence p a p.answer r ∧ a.recorded.effects.isEmpty = true ∧
      a.translation.model.M.plain = true := plain_receipt h

theorem verified_keyed {p sites r} (h : Verified p (some sites) r) :
    (∃ i k, dispatch p = some (.keyed i k)) ∧ ∀ t, ¬ Verified p none t := by
  obtain ⟨_, hr⟩ := (show ∃ s, KeyedReceipt p sites r s from h)
  obtain ⟨_, ⟨a⟩, _⟩ := hr.checked
  refine ⟨⟨_, _, a.selection⟩, ?_⟩
  intro t hp
  exact hr.disjoint.1 (show dispatch p = some .plain ∧ Established p t from hp).1

theorem RoutedReceipt.engine {p sites r s} (h : RoutedReceipt p sites r s) :
    s.binding.mode = .engineLinked := by
  cases sites with
  | some => exact KeyedReceipt.engine h
  | none =>
    change dispatch p = some .plain ∧ ReceiptFor p r s at h
    exact h.2.engine

theorem RoutedReceipt.accepted {p sites r s} (h : RoutedReceipt p sites r s) :
    s.accepts limits p.graph p.call (evidence p.graph p.id.model s.binding) = true := by
  cases sites with
  | some => exact KeyedReceipt.accepted h
  | none =>
    change dispatch p = some .plain ∧ ReceiptFor p r s at h
    exact h.2.accepted

theorem RoutedReceipt.result_eq {p sites r t s} (h : RoutedReceipt p sites r s)
    (k : RoutedReceipt p sites t s) : r = t := by
  cases sites with
  | some => exact KeyedReceipt.result_eq h k
  | none =>
    change dispatch p = some .plain ∧ ReceiptFor p r s at h
    change dispatch p = some .plain ∧ ReceiptFor p t s at k
    exact ReceiptFor.result_eq h.2 k.2

theorem RoutedReceipt.source {p sites r s} (h : RoutedReceipt p sites r s) :
    match (generalizing := false) s.claim with
    | .closure _ => SourceSem.Domain.FiniteClaim limits p.graph p.id.model p.options
    | .failure f why tr =>
      FiniteViolation limits p.graph p.id.model p.options tr (ofPhysical f) ∧
      SourceSem.EngineNames p.graph p.id.model tr (ofPhysical f) ∧
      s.binding.reads f = some why := by
  cases sites with
  | none =>
    change dispatch p = some .plain ∧ ReceiptFor p r s at h
    exact h.2.source
  | some x =>
    change KeyedReceipt p x r s at h
    obtain ⟨_, ⟨a⟩, _⟩ := h.checked
    have ok := receipt_sound (call := p.call) (r := s)
      a.translation.agreement.unrecorded h.accepted
    cases hc : s.claim with
    | closure ss => exact (ok.1 ss hc).1
    | failure f why tr =>
      obtain ⟨bad, _, read⟩ := ok.2 f why tr hc
      exact ⟨bad, receipt_reported (call := p.call) (r := s) h.accepted f why tr hc, read⟩

end F0029.RustSearch.ReadBack

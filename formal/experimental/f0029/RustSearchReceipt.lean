import RustSearch

/- Downstream projection only. Keep the #585 proof and the #581 decision
   on one typed input. No requotation, search, transport or file output. -/
namespace F0029.RustSearch
open Pipeline SourceSem.Outcome

set_option Elab.async false

/-- Original order for both the cover and the chronological trace. The
    request index is separate from the physical predicate slot. -/
def Projects (p : Packet) (a : Links p) :
    Answer → Result → _root_.Scope.Claim SourceSem.Val → Prop
  | .closure xs, .closure n, .closure ss =>
    xs.length = n ∧ sourceRows p.program xs = some ss ∧
    Lowering.IRSafe a.ir ∧ SafeC a.translation.model.M
  | .invariant observed xs, .invariant name i slot n,
      .failure (.predicateFalse j) (.invariant occ) ss =>
    observed = name ∧ xs.length = n ∧ sourceRows p.program xs = some ss ∧
    p.requests[i]?.map Request.name = some name ∧
    a.binding.invariants[i]? = some occ ∧ occ.index = i ∧ j = slot ∧
    Replay a.ir i xs ∧ NamedFailure a.translation.model.M (traceOf p xs) slot
  | .deadlock xs, .deadlock n, .failure .deadlock .deadlock ss =>
    xs.length = n ∧ sourceRows p.program xs = some ss ∧
    a.binding.reads .deadlock = some .deadlock ∧ Blocked.Replay a.ir xs ∧
    Blocked.translated a.translation.model.M (traceOf p xs) = true
  | _, _, _ => False

/-- A source receipt for this exact packet and result. `checked` retains
    the full evidence, including F0020 and the produced F0029 instance. -/
structure ReceiptFor (p : Packet) (r : Result) (s : _root_.Scope.Receipt SourceSem.Val) : Prop where
  checked : ∃ a : Links p, s.binding = a.binding ∧
    Evidence p a p.answer r ∧ Projects p a p.answer r s.claim
  engine : s.binding.mode = .engineLinked
  accepted : s.accepts limits p.graph p.call (evidence p.graph p.id.model s.binding) = true

/-- The current gate requires an empty recorded effects table and
    a plain model. It gives no semantics for a handler. -/
theorem Links.restrictions {p} (a : Links p) :
    a.recorded.effects.isEmpty = true ∧
    a.translation.model.M.plain = true := by
  have ok := a.inventory
  unfold align at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    simp only [Model.plain, Bool.and_eq_true]
    repeat cases ‹_ ∧ _›
    exact ⟨by assumption, ⟨⟨by assumption, by assumption⟩, by assumption⟩, by assumption⟩
  · contradiction

private theorem mappedRows {prog xs cs ss} (h : SameRows prog xs cs ss) :
    sourceRows prog xs = some ss := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [sourceRows, head, ih]

private theorem agreement {g m b} (h : SourceSem.Outcome.Agrees g m b) :
    agrees g m b = true := by
  unfold SourceSem.Outcome.Agrees at h
  unfold agrees
  split at h
  · simpa using h
  · cases h

/-- Consume Run.verified without importing the model-specific proof here. -/
theorem Established.receipt {p r} (h : Established p r) : ∃ s, ReceiptFor p r s := by
  obtain ⟨a, e⟩ := h
  have keep := e
  generalize ha : p.answer = ans at e
  cases e with
  | @closure _ ss _ _ _ _ _ _ ir safe rows _ _ source _ agree =>
    refine ⟨⟨a.binding, .closure ss⟩, ⟨a, rfl, keep, ?_⟩, a.engine, ?_⟩
    · rw [ha]
      exact ⟨rfl, mappedRows rows, ir, safe⟩
    · simp [Scope.Receipt.accepts, a.bound, evidence, agreement agree, source]
  | @deadlock _ ss read replay _ _ blocked _ _ mapped source _ _ agree =>
    refine ⟨⟨a.binding, .failure .deadlock .deadlock ss⟩,
      ⟨a, rfl, keep, ?_⟩, a.engine, ?_⟩
    · rw [ha]
      exact ⟨rfl, mapped, read, replay, blocked⟩
    · simp [Scope.Receipt.accepts, a.bound, read, evidence, agreement agree, ofPhysical, source]
  | @invariant _ ss _ slot _ _ _ occ _ req atIndex idx read replay
        _ _ named _ _ mapped source _ _ agree =>
    refine ⟨⟨a.binding, .failure (.predicateFalse slot) (.invariant occ) ss⟩,
      ⟨a, rfl, keep, ?_⟩, a.engine, ?_⟩
    · rw [ha]
      exact ⟨rfl, rfl, mapped, req, atIndex, idx, rfl, replay, named⟩
    · simp [Scope.Receipt.accepts, a.bound, read, evidence, agreement agree, ofPhysical, source]

/-- #581 source reading, including the engine's failure order. -/
theorem ReceiptFor.source {p r s} (h : ReceiptFor p r s) :
    match (generalizing := false) s.claim with
    | .closure _ => SourceSem.Domain.FiniteClaim limits p.graph p.id.model p.options
    | .failure f why tr =>
      FiniteViolation limits p.graph p.id.model p.options tr (ofPhysical f) ∧
      SourceSem.EngineNames p.graph p.id.model tr (ofPhysical f) ∧
      s.binding.reads f = some why := by
  obtain ⟨a, _⟩ := h.checked
  have ok := receipt_sound (call := p.call) (r := s) a.plainOK h.accepted
  cases hc : s.claim with
  | closure ss => exact (ok.1 ss hc).1
  | failure f why tr =>
    obtain ⟨bad, _, read⟩ := ok.2 f why tr hc
    exact ⟨bad, receipt_reported (call := p.call) (r := s) h.accepted f why tr hc, read⟩

/-- A fixed packet and source receipt cannot support two result summaries. -/
theorem ReceiptFor.result_eq {p r r' s} (h : ReceiptFor p r s) (k : ReceiptFor p r' s) :
    r = r' := by
  obtain ⟨_, _, _, left⟩ := h.checked
  obtain ⟨_, _, _, right⟩ := k.checked
  generalize p.answer = ans, s.claim = c at left right
  unfold Projects at left
  split at left
  · cases r' with
    | closure n =>
      simp only [Projects] at right
      exact congrArg Result.closure (left.1.symm.trans right.1)
    | invariant | deadlock => simp [Projects] at right
  · cases r' with
    | closure | deadlock => simp [Projects] at right
    | invariant =>
      simp only [Projects] at right
      obtain ⟨rfl, rfl, _, _, _, rfl, rfl, _⟩ := left
      obtain ⟨rfl, rfl, _, _, _, rfl, rfl, _⟩ := right
      rfl
  · cases r' with
    | deadlock n =>
      simp only [Projects] at right
      exact congrArg Result.deadlock (left.1.symm.trans right.1)
    | closure | invariant => simp [Projects] at right
  · contradiction

#print axioms Links.restrictions
#print axioms Established.receipt
#print axioms ReceiptFor.source
#print axioms ReceiptFor.result_eq

end F0029.RustSearch

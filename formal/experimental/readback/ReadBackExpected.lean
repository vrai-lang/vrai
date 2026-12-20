import ReadBackOutcomes

/- Proposed #577 reference types. Review these independently of the proofs.
   They describe retained packets, not installed certifications. -/
namespace ReadBackExpected
open F0029.RustSearch F0029.RustSearch.ReadBack
open Pipeline Pipeline.Surface SourceSem.Outcome

def projection : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r : Result},
    Verified p sites r → ∃ receipt, RoutedReceipt p sites r receipt

def plain : Prop :=
  ∀ {p : Packet} {r : Result}, route p.graph p.id.model = some .plain →
    (Verified p none r ↔ Established p r)

def restrictions : Prop :=
  ∀ {p : Packet} {r : Result}, Verified p none r →
    (∃ s, ReceiptFor p r s) ∧
    ∃ a : Links p, Evidence p a p.answer r ∧ a.recorded.effects.isEmpty = true ∧
      a.translation.model.M.plain = true

def exclusive : Prop :=
  ∀ {p : Packet} {sites : Keyed.ExtraSites} {r : Result}, Verified p (some sites) r →
    (∃ i handler, dispatch p = some (.keyed i handler)) ∧ ∀ other, ¬ Verified p none other

def independent : Prop :=
  ∀ {p : Packet} {sites : Keyed.ExtraSites} {n : Nat} {s : _root_.Scope.Receipt SourceSem.Val},
    KeyedReceipt p sites (.closure n) s →
      (∃ rows, s.claim = .closure rows ∧ SourceSem.checkSafe p.graph p.id.model rows = true) ∧
        SourceSem.Safe p.graph p.id.model

def engine : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r : Result}
    {s : _root_.Scope.Receipt SourceSem.Val}, RoutedReceipt p sites r s →
      s.binding.mode = .engineLinked

def accepted : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r : Result}
    {s : _root_.Scope.Receipt SourceSem.Val}, RoutedReceipt p sites r s →
      s.accepts limits p.graph p.call (evidence p.graph p.id.model s.binding) = true

def unique : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r t : Result}
    {s : _root_.Scope.Receipt SourceSem.Val},
    RoutedReceipt p sites r s → RoutedReceipt p sites t s → r = t

def source : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r : Result}
    {s : _root_.Scope.Receipt SourceSem.Val}, RoutedReceipt p sites r s →
    match (generalizing := false) s.claim with
    | .closure _ => SourceSem.Domain.FiniteClaim limits p.graph p.id.model p.options
    | .failure slot diagnosis trace =>
      FiniteViolation limits p.graph p.id.model p.options trace (ofPhysical slot) ∧
      SourceSem.EngineNames p.graph p.id.model trace (ofPhysical slot) ∧
      s.binding.reads slot = some diagnosis

def production : Prop :=
  ∀ {p : Packet} {sites : Option Keyed.ExtraSites} {r : Result}
    {s : _root_.Scope.Receipt SourceSem.Val}, RoutedReceipt p sites r s →
    match (generalizing := false) r with
    | .closure _ => ElabSafe (Tr.Frontend.tr p.graph) p.id.model
    | .invariant .. => ElabUnsafe (Tr.Frontend.tr p.graph) p.id.model

open F0029.RustSearch.ReadBack.Tests

def safePacket : Prop := Verified tailWire.1 (some tailWire.2) (.closure 13)

def replayPacket : Prop :=
  Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 0 2)

def wrongSlot : Prop :=
  Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 1 2)

end ReadBackExpected

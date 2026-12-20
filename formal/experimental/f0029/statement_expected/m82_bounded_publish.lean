/- Reviewed reference statements (#577) for the M8.2 bounded_publish family. -/
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

def _root_.StatementReference.«F0029.Induction.Run.checkedBounded» : Prop :=
  ∀ n : Nat, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

def _root_.StatementReference.«F0029.Induction.Run.checkedStamp» : Prop :=
  ∀ (n : Nat) (pos : 0 < n),
    request.2 = "workers" ∧ header.labels.length = 2 ∧
    header.invs.map key = ["State::recorded"] ∧
    (instanceAtSize n pos).source.index 0 = 1 ∧
    Tr.accept (graphAt n) "workers" = .ok (familyFull n) ∧
    (familyFull n).invNames = ["(declared types)", "recorded"] ∧
    (familyFull n).model.M.invs = [stampTest.e, (goalTm n).e] ∧
    (familyFull n).inductiveInv = some [stampTest] ∧
    (familyFull n).model.M.deadlock = true

def _root_.StatementReference.«F0029.Induction.Run.stampAnchor» : Prop :=
  Tr.accept raw.1 "workers" = .ok (familyFull 2) ∧ ElabSafe (Tr.Frontend.tr raw.1) "workers"

end F0029.Induction.Run

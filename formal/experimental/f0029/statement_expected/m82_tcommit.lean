/- Reviewed reference statements (#577) for the M8.2 tcommit family. -/
namespace F0029.Induction.Run
open Machine Pipeline.Surface

def _root_.StatementReference.«F0029.Induction.Run.checkedCommit» : Prop :=
  ∀ n : Nat, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms"

def _root_.StatementReference.«F0029.Induction.Run.checkedManagers» : Prop :=
  graphAt 3 = raw.1 ∧ raw.2 = "three_rms" ∧ ElabSafe (Tr.Frontend.tr raw.1) "three_rms"

def _root_.StatementReference.«F0029.Induction.Run.commitPolicy» : Prop :=
  ∀ (n : Nat) (pos : 0 < n),
    ∃ t, Tr.accept (graphAt n) "three_rms" = .ok t ∧
      t.invNames = ["consistent"] ∧ t.model.M.invs = [(goalTm n).e] ∧
      t.model.M.deadlock = false ∧ (instanceAtSize n pos).source.frame.header.deadlock = false

end F0029.Induction.Run

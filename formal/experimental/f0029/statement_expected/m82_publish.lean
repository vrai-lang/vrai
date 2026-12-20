/- Reviewed reference statement (#577) for the M8.2 publish family. -/
namespace F0029.Induction.Run
open Pipeline.Surface

def _root_.StatementReference.«F0029.Induction.Run.checkedPublish» : Prop :=
  ∀ n : Nat, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

end F0029.Induction.Run

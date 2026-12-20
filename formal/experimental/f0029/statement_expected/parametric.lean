/- Reviewed reference statements (#577), written apart from the endpoints.
Both the parametric and the record templates must state these. -/
namespace StatementReference
open F0029.Machine F0029.Induction F0029.Induction.Run

def «F0029.Induction.Run.everySize» : Prop :=
  ∀ (n : Nat), 0 < n →
    ∃ c : Checked (graphAt n) request.2, c.source.size = n ∧ Exact c ∧ Result c

def «F0029.Induction.Run.anchor» : Prop := Result F0029.Induction.Run.checked

def «F0029.Induction.Run.inputExact» : Prop := request = raw

end StatementReference

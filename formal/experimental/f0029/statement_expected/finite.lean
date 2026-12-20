/- Reviewed reference statements (#577), written apart from the endpoints.
The audit requires each endpoint's type to equal its reference. -/
namespace StatementReference
open F0029.Machine F0029.Finite

def «F0029.Finite.certify» : Prop :=
  ∀ {g : _root_.Surface.Graph} {name : String} (c : Checked g name) (candidate : Candidate),
    ready c = true → accepts c candidate = true → Certified c candidate

def «F0029.Finite.Run.verified» : Prop :=
  F0029.Finite.Run.graph.models.contains F0029.Finite.Run.selection = true ∧
    Certified F0029.Finite.Run.checked F0029.Finite.Run.claim

end StatementReference

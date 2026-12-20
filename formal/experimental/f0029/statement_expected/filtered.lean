/- Reviewed reference statements (#577), written apart from the endpoints. -/
namespace StatementReference
open F0029.Machine F0029.Finite F0029.Finite.Filtered

def «F0029.Finite.Filtered.certifyFiltered» : Prop :=
  ∀ {g : _root_.Surface.Graph} {name : String} (c : Constrained g name) (p : Candidate),
    ready c.base = true → acceptsFiltered c p = true → CertifiedFiltered c p

def «F0029.Finite.Filtered.Run.verified» : Prop :=
  F0029.Finite.Filtered.Run.graph.models.contains F0029.Finite.Filtered.Run.selection = true ∧
    CertifiedFiltered F0029.Finite.Filtered.Run.checked F0029.Finite.Filtered.Run.claim

end StatementReference

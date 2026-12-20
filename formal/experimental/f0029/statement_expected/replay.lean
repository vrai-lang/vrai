/- Reviewed reference statements (#577), written apart from the endpoints. -/
namespace StatementReference

def «F0029.Induction.Run.verified» : Prop :=
  F0029.Induction.Run.member.source.size = F0029.Induction.Run.width ∧
    F0029.Induction.Run.Exact F0029.Induction.Run.member ∧
    F0029.Induction.Run.member.source.frame.header.invs.length = 1 ∧
    F0029.Induction.Run.member.source.frame.header.deadlock = false ∧
    (F0029.Induction.Run.graphAt F0029.Induction.Run.width).models.contains
      F0029.Induction.Run.request.2 = true ∧
    F0029.Finite.Certified F0029.Induction.Run.member F0029.Induction.Run.witness ∧
    (match F0029.Induction.Run.witness with
      | F0029.Finite.Candidate.failure .. => True
      | F0029.Finite.Candidate.closure _ => False)

def «F0029.Induction.Run.inputExact» : Prop :=
  F0029.Induction.Run.request = F0029.Induction.Run.raw

end StatementReference

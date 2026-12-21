import B1Safety
import ProductionStart

namespace B1.V1.Safety
open Surface F0029 Receiver SetupProof Production

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}

-- Block 10 CP4 adapter. starts has already equated both runBlock
-- readings at the same firstPass layout, for this very load and plan.
theorem produced (s : Formed g c h q) (room : Within q.cost) :
    ∃ k : Machine.Checked g c.model, Machine.produce g c.model = some k ∧
      Finite.ready k = true ∧
      (SourceSem.Safe g c.model ↔ Pipeline.Safe k.model) ∧
      (SourceSem.Safe g c.model ↔ k.source.safe) := by
  obtain ⟨k,hit,ready,_,_,_,_,_,d,_,links,_,_,paired⟩ := Production.starts s room
  rw [links.init,links.next] at paired
  exact ⟨k,hit,ready,safe_iff d paired links.plan links.constants links.assumptions,
    source_iff d paired links.plan links.constants links.assumptions⟩

#print axioms produced
end B1.V1.Safety

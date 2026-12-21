import B1BridgeReach
import B1BridgeReady

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}

-- One frame and start, then one common choice of tables for both
-- actions. The Checked consequences use the original graph and name.
theorem connect (s : Formed g c h q) (room : Within q.cost) :
    ∃ u fr σ xs last, Origin g c h q u fr σ xs last ∧
      ∀ ms hs, ∃ init next, Pairing fr σ last ms hs init next ∧
        (∀ depth, Correspondence fr σ (begins init depth) (yields next depth)) ∧
        ∀ k : Machine.Checked g c.model, k.source.plan.init = init →
          k.source.plan.constants = [] →
          (k.source.assumes = [] → Finite.ready k = true) ∧
          (k.source.plan.next = next → Correspondence fr σ k.model.Init k.model.Next) := by
  obtain ⟨u,fr,σ,xs,last,o⟩ := derive s room
  refine ⟨u,fr,σ,xs,last,o,?_⟩
  intro ms hs
  obtain ⟨init,next,p⟩ := o.plans ms hs
  refine ⟨init,next,p,p.reach,?_⟩
  intro k entry empty
  exact ⟨p.ready k entry empty,fun step => p.checked k entry step empty⟩

#print axioms connect
end B1.V1.Bridge

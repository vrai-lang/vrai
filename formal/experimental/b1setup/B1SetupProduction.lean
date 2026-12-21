import B1SetupAgreement

namespace B1.V1.SetupProof
open Surface F0029

-- Stop before the first method. The right side may still fail.
structure Cut (g : Graph) (c : Scope.Invocation) (h : Header) (q : Candidate)
    (ctx : SourceSem.Ctx) (u : Frame.Input) : Prop where
  prepared : Prepared h ctx u
  pass : ∃ xs last, Pass.Source g c h q xs ∧
    Pass.Finished (base h.state) xs (globals h.items) last ∧
    Machine.resolveInline h.items u =
      Pass.remaining u h.methods last (Receiver.packed (columns h.state)) (generated h.state)

-- The helper obligation is indexed by the original pass recovered from
-- formation. The caller never supplies a layout, method list or projection.
theorem production {g c h q ctx starts u} (s : Formed g c h q) (room : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (aligned : ctx.frame.state = h.state) (a : Aligned h u)
    (helpers : ∀ {xs}, Pass.Source g c h q xs → Pass.Compile (base h.state) xs) :
    Cut g c h q ctx u := by
  obtain ⟨p,i,decl,prefixOK⟩ := setup s room ready aligned a
  obtain ⟨xs,src⟩ := Pass.source s
  obtain ⟨last,done,eq⟩ := Pass.production src prefixOK p.clean p.empty (helpers src)
  refine ⟨p,xs,last,src,done,?_⟩
  rw [decl.methods]
  exact eq

#print axioms production
end B1.V1.SetupProof

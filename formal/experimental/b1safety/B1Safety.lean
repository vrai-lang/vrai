import B1SafetyLocal
import B1BridgeReady
import B1BridgeReach

namespace B1.V1.Safety
open Surface F0029 Receiver SetupProof Production

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}
variable {last : Machine.Layout}

-- These premises are exactly the plan links. The production adapter
-- obtains them for one occurrence of Plan, including its actual actions.
theorem globalChecks (paired : Bridge.Pairing fr σ last p.methods [] p.init p.next)
    (planEq : k.source.plan = p) (empty : k.source.plan.constants = [])
    (assumes : k.source.assumes = []) : k.model.Global := by
  have first := paired.checkedInit k (congrArg Machine.Program.init planEq) empty
  have none := k.assumptions
  rw [Machine.Source.assumptions,assumes,List.map_nil] at none
  have gone := List.map_eq_nil_iff.mp none
  refine ⟨by simp [gone],by rw [first],value σ,?_⟩
  rw [Pipeline.Model.Init,first]
  exact List.mem_cons_self

-- Backward coverage is needed to establish every model-local fact.
-- Forward coverage recovers the source facts, including at the start.
theorem safe_iff (d : Plan g c h q u fr σ p ts)
    (paired : Bridge.Pairing fr σ last p.methods [] p.init p.next)
    (planEq : k.source.plan = p) (empty : k.source.plan.constants = [])
    (assumes : k.source.assumes = []) :
    SourceSem.Safe g c.model ↔ Pipeline.Safe k.model := by
  have reach := paired.checked k (congrArg Machine.Program.init planEq)
    (congrArg Machine.Program.next planEq) empty
  rw [SourceSem.Safe,d.load.ready]
  constructor
  · intro src
    refine ⟨globalChecks (k := k) paired planEq empty assumes,?_⟩
    intro w path
    obtain ⟨r,same,rfl,past⟩ := reach.backward w path
    exact (localAgreement d planEq same).mp (src _ past)
  · intro model v path
    obtain ⟨r,same,rfl,past⟩ := reach.forward v path
    exact (localAgreement d planEq same).mpr (model.2 _ past)

theorem source_iff (d : Plan g c h q u fr σ p ts)
    (paired : Bridge.Pairing fr σ last p.methods [] p.init p.next)
    (planEq : k.source.plan = p) (empty : k.source.plan.constants = [])
    (assumes : k.source.assumes = []) :
    SourceSem.Safe g c.model ↔ k.source.safe :=
  (safe_iff d paired planEq empty assumes).trans k.safe_iff

#print axioms globalChecks
#print axioms safe_iff
#print axioms source_iff
end B1.V1.Safety

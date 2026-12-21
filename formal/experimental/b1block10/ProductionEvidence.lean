import ProductionGlobals
import ProductionBounds
import ModelLoad

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

def Plan.source (d : Plan g c h q u fr σ p ts) : Machine.Source g c.model :=
  ⟨⟨u,d.load.selection.selected⟩,p,ts,[],by rw [d.read]; rfl,d.order.origins,d.order.closed⟩

theorem Plan.empty (d : Plan g c h q u fr σ p ts) :
    p.helpers = [] ∧ p.constants = [] ∧ p.ranges = [] := by
  obtain ⟨_,_,_,done,r⟩ := d.inline.2
  rw [r.exactPlan]
  exact ⟨rfl,done.built.clean.constants,done.built.clean.ranges⟩

-- Keep all ten indexed families tied to the very same plan. In particular
-- every method body is checked even if it contributes no request.
theorem Plan.derivation (d : Plan g c h q u fr σ p ts) (room : Within q.cost) :
    Nonempty (Machine.Derivation d.source) := by
  obtain ⟨xs,l,src,done,r⟩ := d.inline.2
  have state : p.state = packed (columns h.state) := congrArg Machine.Program.state r.exactPlan
  have fs : p.functions = l.functions := congrArg Machine.Program.functions r.exactPlan
  have roots : p.predicates = B0.roots p.methods := congrArg Machine.Program.predicates r.exactPlan
  have bounds : p.generated = generated h.state := congrArg Machine.Program.generated r.exactPlan
  obtain ⟨hs,cs,rs⟩ := d.empty
  have entry : d.source.entry = p.init := by
    unfold Machine.Source.entry
    dsimp only [Plan.source]
    rw [cs]; rfl
  obtain ⟨i⟩ := r.init.evidence
  obtain ⟨n⟩ := r.next.evidence
  obtain ⟨funEv⟩ := globalsTyped src room d.load done
  obtain ⟨methodEv⟩ := r.table.2.2.2
  obtain ⟨bodies⟩ := methods r.order
  obtain ⟨invs⟩ := checks d.prep (namedTyped d.order)
  refine ⟨⟨?_,?_,?_,?_,methodEv,?_,?_,.nil,?_,?_⟩⟩
  · rw [entry]; change Machine.Body _ p.init p.state; rw [state]; exact i
  · change Machine.Body _ p.next p.state
    dsimp only [Plan.source]
    rw [state]; exact n
  · change Machine.Evidence (Machine.Helpers p.state) p.helpers
    rw [hs]; exact .nil
  · change Machine.Evidence _ p.functions
    rw [fs]; exact funEv
  · change Machine.Evidence _ p.constants
    rw [cs]; exact .nil
  · change Machine.Evidence _ p.ranges
    rw [rs]; exact .nil
  · dsimp only [Plan.source]
    rw [state,roots]; exact bodies
  · dsimp only [Machine.Source.checks,Plan.source]
    rw [state,bounds]; exact invs

end B1.V1.Production

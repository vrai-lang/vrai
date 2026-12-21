import B1BridgeStart
import FiniteVerdict

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}
variable {last : Machine.Layout} {ms : List Machine.Function} {hs : List Machine.Helper}
  {init next : Machine.Step}

-- Conditional on the production model and its plan equations. No load
-- result, initial action success or finite readiness is a hypothesis.
theorem Pairing.checkedInit {name} (p : Pairing fr σ last ms hs init next)
    (k : Machine.Checked g name) (entry : k.source.plan.init = init)
    (empty : k.source.plan.constants = []) :
    k.model.evA (fun _ => none) k.model.init = ([value σ],false) := by
  rw [k.initial, Machine.Source.initial, Machine.Source.entry, empty, List.foldr_nil, entry]
  exact p.first _

theorem Pairing.ready {name} (p : Pairing fr σ last ms hs init next)
    (k : Machine.Checked g name) (entry : k.source.plan.init = init)
    (empty : k.source.plan.constants = []) (noAssumes : k.source.assumes = []) :
    Finite.ready k = true := by
  rw [Finite.ready, k.load_eq, p.checkedInit k entry empty,
    Machine.Source.load, Machine.Source.constants, Machine.Source.assumptions, empty, noAssumes]
  rfl

#print axioms Pairing.checkedInit
#print axioms Pairing.ready
end B1.V1.Bridge

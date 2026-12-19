import InstanceTypeCase
import InstanceInput

/- The existing single-carrier declaration proof and the general
allocation proof must use exactly the same initial state and ID. -/
namespace F0029.Instance.Case
open _root_.Surface Family.Decl
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem tables :
    subject = Run.subject ∧ witness.header = Run.frame ∧
    Names.Declared witness file model units book ∧
    book.index witness.owner = some Run.idx ∧
    Tables Run.plan.names Run.idx Run.methods initial Run.declared ∧
    Targets Run.plan.names Run.idx Run.methods Run.header ∧
    Reads Run.declared witness.header witness.filters ∧
    (Check.run false).run initial = bodies.run Run.declared := by
  have same : initial = Run.initial := by kernel_rfl
  have pass : Tables Run.plan.names Run.idx Run.methods initial Run.declared := same.symm ▸ Run.tables
  exact ⟨by kernel_rfl,by kernel_rfl,types,by kernel_rfl,pass,Run.targets,
    selection.reads _ pass.model,pass.rest⟩

#print axioms tables
run_cmd Induction.audit ``tables
end F0029.Instance.Case

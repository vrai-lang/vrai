import InstanceConstantCase
import InstanceValues

namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

def literals := Literal.slots constants
def inputState := Literal.state subject.1 file model units book constants

theorem evaluated : literals ≠ [] ∧ ∀ v ∈ literals, Literal.Agrees witness inputState v := by
  refine ⟨?_,Literal.agree bindings (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)⟩
  have has : literals.isEmpty = false := by kernel_rfl
  intro h
  rw [h] at has
  contradiction

#eval literals.map fun v => (v.key,v.n)
#print axioms evaluated
run_cmd Induction.audit ``evaluated
end F0029.Instance.Case

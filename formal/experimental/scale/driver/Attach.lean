import Join
import Wire
import BoundRows

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

noncomputable def packet := Kernel.capture.1

theorem joined : Bound packet d :=
  ⟨by decide +kernel, rfl, rfl, accepted⟩

-- Keep the same cover. Change only the state type in the executed program.
theorem crossedProgram :
    ¬ Bound {packet with program := {packet.program with state := packet.program.state + 1}} d := by
  intro other
  have eq := congrArg SpockIR.Program.state (joined.program.symm.trans other.program)
  exact Nat.ne_of_lt (Nat.lt_succ_self packet.program.state) eq

-- Same count, members and graph. The Rust order is part of the evidence.
theorem crossedRows : ¬ Bound {packet with answer := .closure d.rows.reverse} d := by
  intro other
  have diff : d.rows.reverse.head? ≠ d.rows.head? := by decide +kernel
  exact diff (congrArg List.head? (Answer.closure.inj other.answer))

#print axioms joined
#print axioms crossedProgram
#print axioms crossedRows
end F0029.Indexed.Sample

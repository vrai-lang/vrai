import Lean.Util.CollectAxioms
import ProofAdmission
import TupleControls

-- Control only. A concrete counterexample to preservation is not a trace.
namespace ProofSource.Run
open TupleProof
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem weakCandidate :
    ∃ p, read original target = some p ∧ escape [1] [3] p ∧ ¬ Obligations p := by
  have hit : (read original target).isSome := by decide +kernel
  have bad : escape [1] [3] ((read original target).get hit) := by tuple_witness
  exact ⟨_, (Option.some_get hit).symm, bad, fun o =>
    bad.2.2.2 (o.preserve.use bad.1.1 bad.1 [3] bad.2.2.1)⟩

#print axioms weakCandidate
run_cmd do
  let axs ← Lean.collectAxioms ``weakCandidate
  unless axs.all (fun n => [``propext, ``Classical.choice, ``Quot.sound].contains n) do
    throwError "unapproved control axiom"
end ProofSource.Run

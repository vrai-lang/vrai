import Pilot

namespace Job
open F0.Canonical SourceDraft Pilot
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def candidate : Option Frontend.Finite.Witness := proposal%
def context := (read subject model).toOption.get (by decide +kernel)

theorem verified : Claim subject model (scope (omitted context.plan)) [] context.plan.pending (verdict candidate) := by
  have bound : Bound subject model context.coverage context := ⟨rfl,rfl⟩
  refine fromCanonical bound (scope_exact _) rfl ?_ (List.cons_ne_nil _ _) rfl ?_
  · intro h
    first
    | exact ⟨rfl,rfl,rfl⟩
    | exact False.elim ((by decide +kernel : ¬ _) (excluded (c := context) h))
  · proveSelected context bound candidate

end Job

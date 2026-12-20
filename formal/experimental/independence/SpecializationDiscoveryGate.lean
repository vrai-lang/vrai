import SpecializationDiscoveryControls
import SpecializationDiscoveryReadback
import SpecializationDiscoveryOutcome
import SpecializationDiscoveryRelocation
import SpecializationDiscoveryQueues
import SpecializationDiscoveryReferences
import SpecializationDiscoveryExecution
import SpecializationDiscoveryMeter
import SpecializationDiscoveryPhases
import SpecializationDiscoveryProjection
import SpecializationDiscoveryMatrix
import SpecializationDiscoveryEvidence
import SpecializationDiscoveryInventory
import SpecializationDiscoveryTraversal
import SpecializationDiscoveryOccurrence
import SpecializationDiscoveryDeclarations
import SpecializationDiscoverySource
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.Discovery

open Lean Elab Command in
run_cmd do
  for decl in [``read_origin, ``read_metered, ``metered_reader, ``reader, ``unmetered_gap,
               ``split_run, ``resolved_ground, ``owner_at, ``method_origin, ``definition_origin,
               ``select_origin, ``occurrence_origin, ``selected_method,
               ``call_first, ``visit_nonempty, ``unit_origin,
               ``check_inventory, ``extracted, ``next_twice, ``probes,
               ``Extracted.planned, ``Extracted.reader, ``Extracted.each,
               ``replies_length, ``target_origin, ``refusal, ``emitted, ``Extracted.evidence,
               ``Extracted.selected, ``Extracted.exhausted, ``schedule_sub, ``Extracted.project,
               ``split_callers, ``production_phases,
               ``meter_eq, ``measured, ``meter_stable, ``poll_budget,
               ``execute_eq, ``execute_stable, ``executed, ``both_drains, ``execution_ok, ``execution_rejected,
               ``Hit.selected_key, ``references_sound,
               ``allocated_sound, ``queues_sound, ``Queues.cost,
               ``tail_eq, ``reads_sound, ``installed_sound, ``jobs_sound, ``relocated, ``Installed.translate_eq, ``RecordedJobs.translation,
               ``diagnostic_sound, ``reconcile_sound, ``assess_sound, ``agreement, ``rejection, ``exhausted_first, ``exhausted_second, ``exhausted_limit, ``Agreement.front, ``Agreement.complete, ``independence, ``rejection_iff] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms read_origin
#print axioms read_metered
#print axioms metered_reader
#print axioms unmetered_gap
#print axioms reader
#print axioms split_run
#print axioms resolved_ground
#print axioms owner_at
#print axioms method_origin
#print axioms definition_origin
#print axioms select_origin
#print axioms occurrence_origin
#print axioms selected_method
#print axioms call_first
#print axioms visit_nonempty
#print axioms unit_origin
#print axioms check_inventory
#print axioms extracted
#print axioms next_twice
#print axioms probes
#print axioms Extracted.planned
#print axioms Extracted.reader
#print axioms Extracted.each
#print axioms replies_length
#print axioms target_origin
#print axioms refusal
#print axioms emitted
#print axioms Extracted.evidence
#print axioms Extracted.selected
#print axioms Extracted.exhausted
#print axioms schedule_sub
#print axioms Extracted.project
#print axioms split_callers
#print axioms production_phases
#print axioms meter_eq
#print axioms measured
#print axioms meter_stable
#print axioms poll_budget
#print axioms execute_eq
#print axioms execute_stable
#print axioms executed
#print axioms both_drains
#print axioms execution_ok
#print axioms execution_rejected
#print axioms Hit.selected_key
#print axioms references_sound
#print axioms allocated_sound
#print axioms queues_sound
#print axioms Queues.cost
#print axioms tail_eq
#print axioms reads_sound
#print axioms installed_sound
#print axioms jobs_sound
#print axioms relocated
#print axioms Installed.translate_eq
#print axioms RecordedJobs.translation
#print axioms diagnostic_sound
#print axioms reconcile_sound
#print axioms assess_sound
#print axioms agreement
#print axioms rejection
#print axioms exhausted_first
#print axioms exhausted_second
#print axioms exhausted_limit
#print axioms Agreement.front
#print axioms Agreement.complete
#print axioms independence
#print axioms rejection_iff
end Independence.Discovery

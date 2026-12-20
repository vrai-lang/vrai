import SemOutcome
import SemVerdictControls
import ScopeReceiptJoint

/-!
# The lost update as a bound finite receipt (#581, #585)

Instances of `SemOutcome` on the quoted lost update graph, kept apart from the generic
statements so a consumer of the API imports no fixture.
-/

namespace SourceSem.Outcome.LostUpdate
open Surface SourceSem.Domain SourceSem.Outcome

/-! The engine-linked bindings `bindingOne` and `bindingTwo` are the classifier's, and `Bound`
holds for them by kernel decision (`Scope.ReceiptJoint`). Agreement with the semantics'
slots and deadlock policy is decided here, and the semantic premises in
`SemVerdictControls`. The plain checker's acceptance stays a hypothesis, evaluated by the
`#guard`s below on the same graph term. -/

open SourceSem.Fixtures Scope.ReceiptJoint

theorem one_proc_agrees : agrees lostUpdate "one_proc" bindingOne = true := by decide +kernel

theorem two_procs_agrees : agrees lostUpdate "two_procs" bindingTwo = true := by decide +kernel

theorem two_procs_reads :
    bindingTwo.reads (.predicateFalse 0) = some (.invariant lostOcc) := by decide +kernel

#guard (Check.checkModel lostUpdate "one_proc" false).toOption.isSome
#guard (Check.checkModel lostUpdate "two_procs" false).toOption.isSome

open SourceSem.VerdictControls in
theorem one_proc_claim {p : Check.St}
    (plainCheckerAccepts : Check.checkModel lostUpdate "one_proc" false = .ok p) :
    FiniteClaim lim lostUpdate "one_proc" (engine "one_proc").options ∧
      Agrees lostUpdate "one_proc" bindingOne :=
  source_closure (call := engine "one_proc") plainCheckerAccepts one_proc_bound one_proc_agrees
    one_proc_closure

open SourceSem.VerdictControls in
theorem two_procs_claim {p : Check.St}
    (plainCheckerAccepts : Check.checkModel lostUpdate "two_procs" false = .ok p) :
    FiniteViolation lim lostUpdate "two_procs" (engine "two_procs").options twoProcs lost ∧
      Agrees lostUpdate "two_procs" bindingTwo ∧
      bindingTwo.reads (.predicateFalse 0) = some (.invariant lostOcc) :=
  source_replay (call := engine "two_procs") plainCheckerAccepts two_procs_bound two_procs_agrees
    two_procs_reads two_procs_replay_checked

/-- The engine's order names the same failure as `diagnose` on the lost update trace, so
the reported `State::no_lost_update` is certified. -/
theorem two_procs_reported_checked :
    checkReported lostUpdate "two_procs" VerdictControls.twoProcs VerdictControls.lost = true := by
  decide +kernel

open SourceSem.VerdictControls in
theorem two_procs_reported {p : Check.St}
    (plainCheckerAccepts : Check.checkModel lostUpdate "two_procs" false = .ok p) :
    FiniteViolation lim lostUpdate "two_procs" (engine "two_procs").options twoProcs lost ∧
      EngineNames lostUpdate "two_procs" twoProcs lost ∧
      Agrees lostUpdate "two_procs" bindingTwo ∧
      bindingTwo.reads (.predicateFalse 0) = some (.invariant lostOcc) :=
  source_reported (call := engine "two_procs") plainCheckerAccepts two_procs_bound
    two_procs_agrees two_procs_reads two_procs_reported_checked

end SourceSem.Outcome.LostUpdate

#print axioms SourceSem.Outcome.LostUpdate.one_proc_agrees
#print axioms SourceSem.Outcome.LostUpdate.two_procs_agrees
#print axioms SourceSem.Outcome.LostUpdate.two_procs_reads
#print axioms SourceSem.Outcome.LostUpdate.one_proc_claim
#print axioms SourceSem.Outcome.LostUpdate.two_procs_claim
#print axioms SourceSem.Outcome.LostUpdate.two_procs_reported_checked
#print axioms SourceSem.Outcome.LostUpdate.two_procs_reported

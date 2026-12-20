import SemDomain
import SemVerdict
import ScopeReceipt
import SemVerdictControls

/-!
# Source outcomes of a bound finite receipt (#581)

The closure and replay theorems of `SemVerdict`, stated for a receipt whose binding is the
one the classifier admitted (`Scope.Bound`) and tied to the premises of
`Domain.finite_claim`: the plain checker accepts the graph and model, and the classifier
admits the invocation. A missing premise withholds the claim.

* Closure gives a `FiniteClaim`.
* Replay gives a `FiniteViolation`: the same domain premises, a replay of the reported
  trace start first, and the receipt's source reading of the failure. It settles the one
  failing slot at the last state. Every other request stays open.

The receipt's `Physical` failure is the semantics' `Failure` under another name; the
mirror is a bijection, proved below.
-/

namespace SourceSem.Outcome
open Surface SourceSem.Domain

def toPhysical : Failure → Scope.Physical
  | .stepFault => .stepFault
  | .predicateFault i => .predicateFault i
  | .predicateFalse i => .predicateFalse i
  | .deadlock => .deadlock

def ofPhysical : Scope.Physical → Failure
  | .stepFault => .stepFault
  | .predicateFault i => .predicateFault i
  | .predicateFalse i => .predicateFalse i
  | .deadlock => .deadlock

theorem of_to (f : Failure) : ofPhysical (toPhysical f) = f := by cases f <;> rfl

theorem to_of (f : Scope.Physical) : toPhysical (ofPhysical f) = f := by cases f <;> rfl

/-- The semantics' check of a receipt's evidence for model `m` of `g`. -/
def evidence (g : Graph) (m : String) : Scope.Claim Val → Bool
  | .closure S => checkSafe g m S
  | .failure f _ tr => checkReplay g m tr (ofPhysical f)

/-- The joint finite violation for one invocation: the domain premises of `FiniteClaim`, and
a replay of the trace to the reported first failure. -/
structure FiniteViolation (lim : Scope.Limits) (g : Graph) (m : String)
    (opts : List (String × String)) (tr : List Val) (f : Failure) : Prop where
  inCheckerDomain : ∃ p, Check.checkModel g m false = .ok p
  admitted : Scope.InScope lim g ⟨m, opts⟩
  unwitnessed : ¬ ∃ r, Scope.SourceWitnessed lim g ⟨m, opts⟩ r
  replay : Replay g m tr f

/-- The source closure theorem for a bound receipt. -/
theorem source_closure {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {b : Scope.Binding} {p : Check.St} {S : List Val}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (bound : Scope.Bound lim g call b)
    (closureChecked : checkSafe g call.model S = true) :
    FiniteClaim lim g call.model call.options :=
  finite_claim lim call.options plainCheckerAccepts (Scope.bound_inScope bound)
    (closure_safe closureChecked)

/-- The source replay theorem for a bound receipt: the domain premises, the replay, and the
source failure the binding reads off the physical one. -/
theorem source_replay {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {b : Scope.Binding} {p : Check.St} {tr : List Val} {f : Failure}
    {why : Scope.SourceFailure}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (bound : Scope.Bound lim g call b)
    (reads : b.reads (toPhysical f) = some why)
    (replayChecked : checkReplay g call.model tr f = true) :
    FiniteViolation lim g call.model call.options tr f ∧ b.reads (toPhysical f) = some why :=
  have admits := Scope.bound_inScope bound
  ⟨{ inCheckerDomain := ⟨p, plainCheckerAccepts⟩
     admitted := admits
     unwitnessed := (Scope.classify_checked lim call.options plainCheckerAccepts).1.mp admits
     replay := checkReplay_sound replayChecked }, reads⟩

/-- An accepted receipt, read through the semantics' evidence check, is a source claim:
a closure is a `FiniteClaim`, a failure is a `FiniteViolation` read in source terms. -/
theorem receipt_sound {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {p : Check.St} {r : Scope.Receipt Val}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (accepted : r.accepts lim g call (evidence g call.model) = true) :
    (∀ S, r.claim = .closure S → FiniteClaim lim g call.model call.options) ∧
    (∀ f why tr, r.claim = .failure f why tr →
      FiniteViolation lim g call.model call.options tr (ofPhysical f) ∧
        r.binding.reads f = some why) := by
  obtain ⟨hb, he, hr⟩ := Scope.accepts_sound accepted
  refine ⟨fun S e => ?_, fun f why tr e => ?_⟩
  · rw [e] at he
    exact source_closure plainCheckerAccepts hb he
  · rw [e] at he
    have hw := hr f why tr e
    have := source_replay (f := ofPhysical f) plainCheckerAccepts hb (by rw [to_of]; exact hw) he
    exact ⟨this.1, hw⟩

/-! ## The lost update

The semantic premises are kernel-checked in `SemVerdictControls`. The plain checker's
acceptance and the receipt binding stay hypotheses: the kernel does not reduce the
checker's or the classifier's string splitting, so they are established by evaluation
(`#guard` in the classifier's controls) and not by a proof term here. -/

open SourceSem.Fixtures SourceSem.VerdictControls in
theorem one_proc_claim {lim : Scope.Limits} {opts : List (String × String)}
    {b : Scope.Binding} {p : Check.St}
    (plainCheckerAccepts : Check.checkModel lostUpdate "one_proc" false = .ok p)
    (bound : Scope.Bound lim lostUpdate ⟨"one_proc", opts⟩ b) :
    FiniteClaim lim lostUpdate "one_proc" opts :=
  source_closure plainCheckerAccepts bound one_proc_closure

open SourceSem.Fixtures SourceSem.VerdictControls in
theorem two_procs_claim {lim : Scope.Limits} {opts : List (String × String)}
    {b : Scope.Binding} {p : Check.St} {why : Scope.SourceFailure}
    (plainCheckerAccepts : Check.checkModel lostUpdate "two_procs" false = .ok p)
    (bound : Scope.Bound lim lostUpdate ⟨"two_procs", opts⟩ b)
    (reads : b.reads (.predicateFalse 0) = some why) :
    FiniteViolation lim lostUpdate "two_procs" opts twoProcs lost ∧
      b.reads (.predicateFalse 0) = some why :=
  source_replay plainCheckerAccepts bound reads two_procs_replay_checked

end SourceSem.Outcome

#print axioms SourceSem.Outcome.of_to
#print axioms SourceSem.Outcome.to_of
#print axioms SourceSem.Outcome.source_closure
#print axioms SourceSem.Outcome.source_replay
#print axioms SourceSem.Outcome.receipt_sound
#print axioms SourceSem.Outcome.one_proc_claim
#print axioms SourceSem.Outcome.two_procs_claim

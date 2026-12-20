import SemDomain
import SemVerdict
import SemEngine
import ScopeReceipt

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

This module imports no fixture or control module; the lost update instances are in
`SemOutcomeLostUpdate`.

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

/-- The binding and the semantics read the same physical slots and the same deadlock
policy. Nothing proves this for every graph: the classifier's inventory and the semantics'
frame find generated checks and read the deadlock entry independently. So the evidence
check decides it for each receipt. -/
def Agrees (g : Graph) (m : String) (b : Scope.Binding) : Prop :=
  match load g m with
  | .ready ctx _ => ctx.frame.slots = .ok b.slots ∧ ctx.frame.deadlock.enabled = b.deadlock.enabled
  | _ => False

def agrees (g : Graph) (m : String) (b : Scope.Binding) : Bool :=
  match load g m with
  | .ready ctx _ =>
    decide (ctx.frame.slots = .ok b.slots) && decide (ctx.frame.deadlock.enabled = b.deadlock.enabled)
  | _ => false

theorem agrees_sound {g : Graph} {m : String} {b : Scope.Binding} (h : agrees g m b = true) :
    Agrees g m b := by
  unfold agrees at h
  unfold Agrees
  split at h
  · simpa using h
  · cases h

/-- The binding's slot for a physical failure: the slot at its index for a predicate
failure, none otherwise. -/
def boundSlot (b : Scope.Binding) : Failure → Option Scope.Slot
  | .predicateFault i | .predicateFalse i => b.slots[i]?
  | _ => none

/-- Under agreement, the slot the semantics names for a failure is the binding's slot, and
an enabled deadlock in the semantics is enabled in the binding. -/
theorem agrees_names {g : Graph} {m : String} {b : Scope.Binding} (h : Agrees g m b) :
    match load g m with
    | .ready ctx _ => (∀ f : Failure, f.slot? ctx.frame = .ok (boundSlot b f)) ∧
        (ctx.frame.deadlock.enabled = true → b.deadlock.enabled = true)
    | _ => False := by
  unfold Agrees at h
  split at h
  · refine ⟨fun f => ?_, fun d => h.2 ▸ d⟩
    cases f <;> simp [Failure.slot?, boundSlot, h.1, Res.bind] <;> rfl
  · cases h

/-- The semantics' check of a receipt's evidence for model `m` of `g` under binding `b`:
the binding agrees with the semantics' slots and deadlock policy, and the states close or
the trace replays to the reported failure with both orders of failure naming it. Where the
engine's order and `diagnose` name different failures, the report is withheld. -/
def evidence (g : Graph) (m : String) (b : Scope.Binding) : Scope.Claim Val → Bool
  | .closure S => agrees g m b && checkSafe g m S
  | .failure f _ tr => agrees g m b && checkReported g m tr (ofPhysical f)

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
    (agreed : agrees g call.model b = true)
    (closureChecked : checkSafe g call.model S = true) :
    FiniteClaim lim g call.model call.options ∧ Agrees g call.model b :=
  ⟨finite_claim lim call.options plainCheckerAccepts (Scope.bound_inScope bound)
    (closure_safe closureChecked), agrees_sound agreed⟩

/-- The source replay theorem for a bound receipt: the domain premises, the replay, the
binding's agreement with the semantics' slots, so the slot the replay fails names the
binding's slot, and the source failure the binding reads off it. -/
theorem source_replay {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {b : Scope.Binding} {p : Check.St} {tr : List Val} {f : Failure}
    {why : Scope.SourceFailure}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (bound : Scope.Bound lim g call b)
    (agreed : agrees g call.model b = true)
    (reads : b.reads (toPhysical f) = some why)
    (replayChecked : checkReplay g call.model tr f = true) :
    FiniteViolation lim g call.model call.options tr f ∧ Agrees g call.model b ∧
      b.reads (toPhysical f) = some why :=
  have admits := Scope.bound_inScope bound
  ⟨{ inCheckerDomain := ⟨p, plainCheckerAccepts⟩
     admitted := admits
     unwitnessed := (Scope.scope_classify lim g call).1.mp admits
     replay := checkReplay_sound replayChecked }, agrees_sound agreed, reads⟩

/-- The source replay theorem for the failure the engine reports: `source_replay`, and the
engine's order names the same failure at the trace's last state. -/
theorem source_reported {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {b : Scope.Binding} {p : Check.St} {tr : List Val} {f : Failure}
    {why : Scope.SourceFailure}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (bound : Scope.Bound lim g call b)
    (agreed : agrees g call.model b = true)
    (reads : b.reads (toPhysical f) = some why)
    (reportChecked : checkReported g call.model tr f = true) :
    FiniteViolation lim g call.model call.options tr f ∧ EngineNames g call.model tr f ∧
      Agrees g call.model b ∧ b.reads (toPhysical f) = some why :=
  have c := checkReported_sound reportChecked
  have r := source_replay plainCheckerAccepts bound agreed reads
    (by simp only [checkReported, Bool.and_eq_true] at reportChecked; exact reportChecked.1)
  ⟨r.1, c.2, r.2⟩

/-- An accepted receipt, read through the semantics' evidence check, is a source claim:
a closure is a `FiniteClaim`, a failure is a `FiniteViolation` read in source terms, and in
both the binding agrees with the semantics, so a failing slot names the bound slot. -/
theorem receipt_sound {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {p : Check.St} {r : Scope.Receipt Val}
    (plainCheckerAccepts : Check.checkModel g call.model false = .ok p)
    (accepted : r.accepts lim g call (evidence g call.model r.binding) = true) :
    (∀ S, r.claim = .closure S →
      FiniteClaim lim g call.model call.options ∧ Agrees g call.model r.binding) ∧
    (∀ f why tr, r.claim = .failure f why tr →
      FiniteViolation lim g call.model call.options tr (ofPhysical f) ∧
        Agrees g call.model r.binding ∧ r.binding.reads f = some why) := by
  obtain ⟨hb, he, hr⟩ := Scope.accepts_sound accepted
  refine ⟨fun S e => ?_, fun f why tr e => ?_⟩
  · rw [e] at he
    simp only [evidence, Bool.and_eq_true] at he
    exact source_closure plainCheckerAccepts hb he.1 he.2
  · rw [e] at he
    simp only [evidence, checkReported, Bool.and_eq_true] at he
    have hw := hr f why tr e
    have := source_replay (f := ofPhysical f) plainCheckerAccepts hb he.1
      (by rw [to_of]; exact hw) he.2.1
    exact ⟨this.1, this.2.1, hw⟩

/-- An accepted receipt's failure is the one the engine's order names too: the evidence
check withholds a receipt whose failure the two orders dispute. -/
theorem receipt_reported {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {r : Scope.Receipt Val}
    (accepted : r.accepts lim g call (evidence g call.model r.binding) = true) :
    ∀ f why tr, r.claim = .failure f why tr → EngineNames g call.model tr (ofPhysical f) := by
  obtain ⟨_, he, _⟩ := Scope.accepts_sound accepted
  intro f why tr e
  rw [e] at he
  simp only [evidence, Bool.and_eq_true] at he
  exact (checkReported_sound he.2).2

end SourceSem.Outcome

#print axioms SourceSem.Outcome.of_to
#print axioms SourceSem.Outcome.to_of
#print axioms SourceSem.Outcome.agrees_sound
#print axioms SourceSem.Outcome.agrees_names
#print axioms SourceSem.Outcome.source_closure
#print axioms SourceSem.Outcome.source_replay
#print axioms SourceSem.Outcome.source_reported
#print axioms SourceSem.Outcome.receipt_sound
#print axioms SourceSem.Outcome.receipt_reported

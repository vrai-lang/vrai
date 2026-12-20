import ScopeReceipt
import SemEngineControls

/-!
# Receipts end to end against the independent semantics (#581)

The source binding and the semantics' own closure and replay checks, composed on the lost
update. Every fact here is decided by the kernel on the quoted graph, including `Bound`,
so the end-to-end statements carry no binding hypothesis. The receipts are engine-linked
runs, as the strict certified CLI on main is invoked.

`Physical` mirrors the semantics' `Failure` constructor for constructor; `toFailure` is
that correspondence, and `toFailure_injective` keeps it one to one.
-/

namespace Scope.ReceiptJoint
open Surface Scope SourceSem SourceSem.Fixtures SourceSem.VerdictControls

def lim : Limits := ⟨127⟩

def toFailure : Physical → Failure
  | .stepFault => .stepFault
  | .predicateFault p => .predicateFault p
  | .predicateFalse p => .predicateFalse p
  | .deadlock => .deadlock

theorem toFailure_injective : ∀ a b : Physical, toFailure a = toFailure b → a = b := by
  intro a b h; cases a <;> cases b <;> simp_all [toFailure]

/-- Every semantic failure has a physical name, so a new `Failure` constructor breaks the
build here until `Physical` and `Binding.reads` cover it. -/
def ofFailure : Failure → Physical
  | .stepFault => .stepFault
  | .predicateFault p => .predicateFault p
  | .predicateFalse p => .predicateFalse p
  | .deadlock => .deadlock

theorem toFailure_surjective : ∀ f : Failure, ∃ p, toFailure p = f := by
  intro f; exact ⟨ofFailure f, by cases f <;> rfl⟩

/-- The semantics' check of a claim's evidence, start-first traces as Rust reports them. A
failure is certified only when the trace replays to it and the engine's order of failures
names it too (`checkReported`), so a trace on which the two orders disagree is refused. -/
def evidence (g : Graph) (m : String) : Claim Val → Bool
  | .closure states => checkSafe g m states
  | .failure f _ trace => checkReported g m trace (toFailure f)

/-- The engine-linked invocation of one model. -/
def engine (m : String) : Invocation :=
  ⟨m, [("experimental-certified-run", ""), ("experimental-require-certification", ""), ("model", m)]⟩

def bindingTwo : Binding where
  mode := .engineLinked
  model := "two_procs"
  options := (engine "two_procs").options
  invariants := [⟨.invariants, 3, 0, ["State", "no_lost_update"], 1307, 1328⟩]
  assumptions := []
  generated := []
  deadlock := .explicit 4 false 1346 1351
  slots := [.request 0]

def bindingOne : Binding where
  mode := .engineLinked
  model := "one_proc"
  options := (engine "one_proc").options
  invariants := [⟨.invariants, 3, 0, ["State", "no_lost_update"], 1511, 1532⟩]
  assumptions := []
  generated := []
  deadlock := .explicit 4 false 1550 1555
  slots := [.request 0]

theorem two_procs_bound : Bound lim lostUpdate (engine "two_procs") bindingTwo := by
  decide +kernel

theorem one_proc_bound : Bound lim lostUpdate (engine "one_proc") bindingOne := by
  decide +kernel

def lostOcc : OccId := ⟨.invariants, 3, 0, ["State", "no_lost_update"], 1307, 1328⟩

def violationReceipt : Receipt Val := ⟨bindingTwo, .failure (.predicateFalse 0) (.invariant lostOcc) twoProcs⟩

def closureReceipt : Receipt Val := ⟨bindingOne, .closure oneProc⟩

theorem violation_accepted :
    violationReceipt.accepts lim lostUpdate (engine "two_procs") (evidence lostUpdate "two_procs") = true := by
  decide +kernel

theorem closure_accepted :
    closureReceipt.accepts lim lostUpdate (engine "one_proc") (evidence lostUpdate "one_proc") = true := by
  decide +kernel

/-- **Violation, end to end.** The receipt is bound to the classifier's inventory of
`two_procs`, the false slot is the written `State::no_lost_update` occurrence, and the
trace is a violation of the independent semantics. -/
theorem two_procs_source_violation :
    Bound lim lostUpdate (engine "two_procs") bindingTwo ∧
    bindingTwo.reads (.predicateFalse 0) = some (.invariant lostOcc) ∧
    Violation lostUpdate "two_procs" twoProcs.reverse (.predicateFalse 0) := by
  obtain ⟨hb, he, hr⟩ := accepts_sound violation_accepted
  exact ⟨hb, hr _ _ _ rfl, replay_violation (checkReported_sound (by simpa [violationReceipt, evidence, toFailure] using he)).1⟩

/-- **Closure, end to end.** -/
theorem one_proc_source_safe :
    Bound lim lostUpdate (engine "one_proc") bindingOne ∧ Safe lostUpdate "one_proc" := by
  obtain ⟨hb, he, _⟩ := accepts_sound closure_accepted
  exact ⟨hb, closure_safe (by simpa [closureReceipt, evidence] using he)⟩

/-! ## Receipt controls -/

def accepts (g : Graph) (m : String) (r : Receipt Val) : Bool :=
  r.accepts lim g (engine m) (evidence g m)

/-- A dropped trace state. -/
theorem dropped_trace_state :
    accepts lostUpdate "two_procs" ⟨bindingTwo, .failure (.predicateFalse 0) (.invariant lostOcc) (twoProcs.eraseIdx 2)⟩ = false := by
  decide +kernel

/-- A changed guard at equal state count: the receipt is checked against the verifier's
own graph, whose `write` guard differs, so the trace does not replay. -/
theorem changed_guard :
    accepts lostUpdateGuard "two_procs" violationReceipt = false := by
  decide +kernel

/-- The guarded graph's own binding: same model, same request, its own spans. -/
def bindingGuard : Binding :=
  { bindingTwo with
    invariants := [⟨.invariants, 3, 0, ["State", "no_lost_update"], 1343, 1364⟩]
    deadlock := .explicit 4 false 1382 1387 }

/-- The changed guard, evidence alone: a receipt bound to the guarded graph itself is
refused because the trace does not replay there. -/
theorem changed_guard_evidence :
    Bound lim lostUpdateGuard (engine "two_procs") bindingGuard ∧
    bindingGuard.reads (.predicateFalse 0) =
      some (.invariant ⟨.invariants, 3, 0, ["State", "no_lost_update"], 1343, 1364⟩) ∧
    evidence lostUpdateGuard "two_procs" violationReceipt.claim = false := by
  decide +kernel

/-- The changed guard, binding alone: with an evidence check that accepts anything, the
original binding is still refused on the guarded graph. -/
theorem changed_guard_binding :
    violationReceipt.accepts lim lostUpdateGuard (engine "two_procs") (fun _ => true) = false := by
  decide +kernel

/-- A dropped closure state. -/
theorem dropped_closure_state :
    accepts lostUpdate "one_proc" ⟨bindingOne, .closure (oneProc.eraseIdx 1)⟩ = false := by
  decide +kernel

/-- A substituted model: the closure receipt of `one_proc` presented for `two_procs`. -/
theorem substituted_model :
    accepts lostUpdate "two_procs" closureReceipt = false ∧
    accepts lostUpdate "two_procs" ⟨bindingTwo, .closure oneProc⟩ = false := by
  decide +kernel

def oneOcc : OccId := ⟨.invariants, 3, 0, ["State", "no_lost_update"], 1511, 1532⟩

/-- The substituted model, binding alone: `one_proc`'s binding, with its own reading of the
failure, on a trace that does replay for `two_procs`. -/
theorem substituted_model_binding :
    bindingOne.reads (.predicateFalse 0) = some (.invariant oneOcc) ∧
    evidence lostUpdate "two_procs" (.failure (.predicateFalse 0) (.invariant oneOcc) twoProcs) = true ∧
    accepts lostUpdate "two_procs" ⟨bindingOne, .failure (.predicateFalse 0) (.invariant oneOcc) twoProcs⟩ = false := by
  decide +kernel

/-- The substituted model, evidence alone: `two_procs`'s own binding with `one_proc`'s
closure states. -/
theorem substituted_model_evidence :
    Bound lim lostUpdate (engine "two_procs") bindingTwo ∧
    evidence lostUpdate "two_procs" (.closure oneProc) = false := by
  decide +kernel

/-- A wrong slot: the same failure claimed at a slot the selection does not have. -/
theorem wrong_slot :
    accepts lostUpdate "two_procs" ⟨bindingTwo, .failure (.predicateFalse 1) (.invariant lostOcc) twoProcs⟩ = false ∧
    accepts lostUpdate "two_procs" ⟨bindingTwo, .failure (.predicateFault 0) (.fault (some (.request 0))) twoProcs⟩ = false := by
  decide +kernel

/-- A receipt for the disputed `false_then_fault` trace, bound to its own model and read
through the binding, is refused whichever failure it reports: `diagnose` names the fault in
slot 1, which replays, and the engine names the false invariant in slot 0. -/
def disputed (f : Physical) : Bool :=
  match admitted lim orders (engine "false_then_fault") with
  | some b => match b.reads f with
    | some why => !accepts orders "false_then_fault" ⟨b, .failure f why (EngineControls.trace [0, 1, 2])⟩
    | none => false
  | none => false

theorem disputed_trace :
    checkReplay orders "false_then_fault" (EngineControls.trace [0, 1, 2]) (.predicateFault 1) = true ∧
    disputed (.predicateFault 1) = true ∧ disputed (.predicateFalse 0) = true := by
  decide +kernel

/-- A proof-only binding does not stand in for the engine-linked run. -/
theorem proof_only_refused :
    accepts lostUpdate "two_procs" ⟨{ bindingTwo with mode := .proofOnly }, violationReceipt.claim⟩ = false := by
  decide +kernel

end Scope.ReceiptJoint

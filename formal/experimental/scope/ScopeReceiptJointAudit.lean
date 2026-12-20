import ScopeReceiptJoint

/-!
# Exact statements and axioms of the end-to-end receipt theorems (#581)

As `ScopeReceiptAudit`, for the theorems decided by the kernel on the lost update.
-/

/-- info: Scope.ReceiptJoint.toFailure_injective : ∀ (a b : Scope.Physical),
  Scope.ReceiptJoint.toFailure a = Scope.ReceiptJoint.toFailure b → a = b -/
#guard_msgs in
#check @Scope.ReceiptJoint.toFailure_injective

/-- info: 'Scope.ReceiptJoint.toFailure_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.toFailure_injective

/-- info: Scope.ReceiptJoint.toFailure_surjective : ∀ (f : SourceSem.Failure), ∃ p, Scope.ReceiptJoint.toFailure p = f -/
#guard_msgs in
#check @Scope.ReceiptJoint.toFailure_surjective

/-- info: 'Scope.ReceiptJoint.toFailure_surjective' does not depend on any axioms -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.toFailure_surjective

/-- info: Scope.ReceiptJoint.two_procs_bound : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
  (Scope.ReceiptJoint.engine "two_procs") Scope.ReceiptJoint.bindingTwo -/
#guard_msgs in
#check @Scope.ReceiptJoint.two_procs_bound

/-- info: 'Scope.ReceiptJoint.two_procs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.two_procs_bound

/-- info: Scope.ReceiptJoint.one_proc_bound : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
  (Scope.ReceiptJoint.engine "one_proc") Scope.ReceiptJoint.bindingOne -/
#guard_msgs in
#check @Scope.ReceiptJoint.one_proc_bound

/-- info: 'Scope.ReceiptJoint.one_proc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.one_proc_bound

/-- info: Scope.ReceiptJoint.violation_accepted : Scope.Receipt.accepts Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
    (Scope.ReceiptJoint.engine "two_procs") (Scope.ReceiptJoint.evidence SourceSem.Fixtures.lostUpdate "two_procs")
    Scope.ReceiptJoint.violationReceipt =
  true -/
#guard_msgs in
#check @Scope.ReceiptJoint.violation_accepted

/-- info: 'Scope.ReceiptJoint.violation_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.violation_accepted

/-- info: Scope.ReceiptJoint.closure_accepted : Scope.Receipt.accepts Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
    (Scope.ReceiptJoint.engine "one_proc") (Scope.ReceiptJoint.evidence SourceSem.Fixtures.lostUpdate "one_proc")
    Scope.ReceiptJoint.closureReceipt =
  true -/
#guard_msgs in
#check @Scope.ReceiptJoint.closure_accepted

/-- info: 'Scope.ReceiptJoint.closure_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.closure_accepted

/-- info: Scope.ReceiptJoint.two_procs_source_violation : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
    (Scope.ReceiptJoint.engine "two_procs") Scope.ReceiptJoint.bindingTwo ∧
  Scope.ReceiptJoint.bindingTwo.reads (Scope.Physical.predicateFalse 0) =
      some (Scope.SourceFailure.invariant Scope.ReceiptJoint.lostOcc) ∧
    SourceSem.Violation SourceSem.Fixtures.lostUpdate "two_procs" SourceSem.VerdictControls.twoProcs.reverse
      (SourceSem.Failure.predicateFalse 0) -/
#guard_msgs in
#check @Scope.ReceiptJoint.two_procs_source_violation

/-- info: 'Scope.ReceiptJoint.two_procs_source_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.two_procs_source_violation

/-- info: Scope.ReceiptJoint.one_proc_source_safe : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
    (Scope.ReceiptJoint.engine "one_proc") Scope.ReceiptJoint.bindingOne ∧
  SourceSem.Safe SourceSem.Fixtures.lostUpdate "one_proc" -/
#guard_msgs in
#check @Scope.ReceiptJoint.one_proc_source_safe

/-- info: 'Scope.ReceiptJoint.one_proc_source_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.one_proc_source_safe

/-- info: Scope.ReceiptJoint.dropped_trace_state : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
    { binding := Scope.ReceiptJoint.bindingTwo,
      claim :=
        Scope.Claim.failure (Scope.Physical.predicateFalse 0) (Scope.SourceFailure.invariant Scope.ReceiptJoint.lostOcc)
          (SourceSem.VerdictControls.twoProcs.eraseIdx 2) } =
  false -/
#guard_msgs in
#check @Scope.ReceiptJoint.dropped_trace_state

/-- info: 'Scope.ReceiptJoint.dropped_trace_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.dropped_trace_state

/-- info: Scope.ReceiptJoint.changed_guard : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdateGuard "two_procs"
    Scope.ReceiptJoint.violationReceipt =
  false -/
#guard_msgs in
#check @Scope.ReceiptJoint.changed_guard

/-- info: 'Scope.ReceiptJoint.changed_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.changed_guard

/-- info: Scope.ReceiptJoint.changed_guard_evidence : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdateGuard
    (Scope.ReceiptJoint.engine "two_procs") Scope.ReceiptJoint.bindingGuard ∧
  Scope.ReceiptJoint.bindingGuard.reads (Scope.Physical.predicateFalse 0) =
      some
        (Scope.SourceFailure.invariant
          { list := Scope.RequestList.invariants, entry := 3, index := 0, key := ["State", "no_lost_update"],
            lo := 1343, hi := 1364 }) ∧
    Scope.ReceiptJoint.evidence SourceSem.Fixtures.lostUpdateGuard "two_procs"
        Scope.ReceiptJoint.violationReceipt.claim =
      false -/
#guard_msgs in
#check @Scope.ReceiptJoint.changed_guard_evidence

/-- info: 'Scope.ReceiptJoint.changed_guard_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.changed_guard_evidence

/-- info: Scope.ReceiptJoint.changed_guard_binding : Scope.Receipt.accepts Scope.ReceiptJoint.lim
    SourceSem.Fixtures.lostUpdateGuard (Scope.ReceiptJoint.engine "two_procs") (fun x => true)
    Scope.ReceiptJoint.violationReceipt =
  false -/
#guard_msgs in
#check @Scope.ReceiptJoint.changed_guard_binding

/-- info: 'Scope.ReceiptJoint.changed_guard_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.changed_guard_binding

/-- info: Scope.ReceiptJoint.dropped_closure_state : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "one_proc"
    { binding := Scope.ReceiptJoint.bindingOne,
      claim := Scope.Claim.closure (SourceSem.VerdictControls.oneProc.eraseIdx 1) } =
  false -/
#guard_msgs in
#check @Scope.ReceiptJoint.dropped_closure_state

/-- info: 'Scope.ReceiptJoint.dropped_closure_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.dropped_closure_state

/-- info: Scope.ReceiptJoint.substituted_model : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
      Scope.ReceiptJoint.closureReceipt =
    false ∧
  Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
      { binding := Scope.ReceiptJoint.bindingTwo, claim := Scope.Claim.closure SourceSem.VerdictControls.oneProc } =
    false -/
#guard_msgs in
#check @Scope.ReceiptJoint.substituted_model

/-- info: 'Scope.ReceiptJoint.substituted_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.substituted_model

/-- info: Scope.ReceiptJoint.substituted_model_binding : Scope.ReceiptJoint.bindingOne.reads (Scope.Physical.predicateFalse 0) =
    some (Scope.SourceFailure.invariant Scope.ReceiptJoint.oneOcc) ∧
  Scope.ReceiptJoint.evidence SourceSem.Fixtures.lostUpdate "two_procs"
        (Scope.Claim.failure (Scope.Physical.predicateFalse 0) (Scope.SourceFailure.invariant Scope.ReceiptJoint.oneOcc)
          SourceSem.VerdictControls.twoProcs) =
      true ∧
    Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
        { binding := Scope.ReceiptJoint.bindingOne,
          claim :=
            Scope.Claim.failure (Scope.Physical.predicateFalse 0)
              (Scope.SourceFailure.invariant Scope.ReceiptJoint.oneOcc) SourceSem.VerdictControls.twoProcs } =
      false -/
#guard_msgs in
#check @Scope.ReceiptJoint.substituted_model_binding

/-- info: 'Scope.ReceiptJoint.substituted_model_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.substituted_model_binding

/-- info: Scope.ReceiptJoint.substituted_model_evidence : Scope.Bound Scope.ReceiptJoint.lim SourceSem.Fixtures.lostUpdate
    (Scope.ReceiptJoint.engine "two_procs") Scope.ReceiptJoint.bindingTwo ∧
  Scope.ReceiptJoint.evidence SourceSem.Fixtures.lostUpdate "two_procs"
      (Scope.Claim.closure SourceSem.VerdictControls.oneProc) =
    false -/
#guard_msgs in
#check @Scope.ReceiptJoint.substituted_model_evidence

/-- info: 'Scope.ReceiptJoint.substituted_model_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.substituted_model_evidence

/-- info: Scope.ReceiptJoint.wrong_slot : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
      { binding := Scope.ReceiptJoint.bindingTwo,
        claim :=
          Scope.Claim.failure (Scope.Physical.predicateFalse 1)
            (Scope.SourceFailure.invariant Scope.ReceiptJoint.lostOcc) SourceSem.VerdictControls.twoProcs } =
    false ∧
  Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
      { binding := Scope.ReceiptJoint.bindingTwo,
        claim :=
          Scope.Claim.failure (Scope.Physical.predicateFault 0)
            (Scope.SourceFailure.fault (some (Scope.Slot.request 0))) SourceSem.VerdictControls.twoProcs } =
    false -/
#guard_msgs in
#check @Scope.ReceiptJoint.wrong_slot

/-- info: 'Scope.ReceiptJoint.wrong_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.wrong_slot

/-- info: Scope.ReceiptJoint.disputed_trace : SourceSem.checkReplay SourceSem.Fixtures.orders "false_then_fault"
      (SourceSem.EngineControls.trace [0, 1, 2]) (SourceSem.Failure.predicateFault 1) =
    true ∧
  Scope.ReceiptJoint.disputed (Scope.Physical.predicateFault 1) = true ∧
    Scope.ReceiptJoint.disputed (Scope.Physical.predicateFalse 0) = true -/
#guard_msgs in
#check @Scope.ReceiptJoint.disputed_trace

/-- info: 'Scope.ReceiptJoint.disputed_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.disputed_trace

/-- info: Scope.ReceiptJoint.proof_only_refused : Scope.ReceiptJoint.accepts SourceSem.Fixtures.lostUpdate "two_procs"
    {
      binding :=
        have __src := Scope.ReceiptJoint.bindingTwo;
        { mode := Scope.Mode.proofOnly, model := __src.model, options := __src.options, invariants := __src.invariants,
          assumptions := __src.assumptions, generated := __src.generated, deadlock := __src.deadlock,
          slots := __src.slots },
      claim := Scope.ReceiptJoint.violationReceipt.claim } =
  false -/
#guard_msgs in
#check @Scope.ReceiptJoint.proof_only_refused

/-- info: 'Scope.ReceiptJoint.proof_only_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ReceiptJoint.proof_only_refused

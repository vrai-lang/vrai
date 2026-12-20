import ReadBackPaths

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline
open SourceSem.Outcome

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
set_option pp.maxSteps 40

/-- Keep both the engine input and its keyed image in execution order.
    Only the core witness checker takes the last state first. -/
def zeroIRRows := raw zero.answer
def zeroSourceRows := bad.a.initial :: bad.a.more
def zeroCoreTrace := traceOf zero zeroIRRows
def zeroOcc : _root_.Scope.OccId := ⟨.invariants,4,0,["State","read_back"],2347,2363⟩

theorem capturedTrace :
    zero.answer = .invariant "State::read_back" zeroIRRows ∧
    zeroIRRows = [bad.a.first,lastZero.1] ∧ zero.distinct = 2 ∧
    readRows zero bad.a.layout bad.a.tags zeroIRRows = some zeroSourceRows ∧
    Aligned bad.a zeroIRRows (coreRows zero.program zeroIRRows) zeroSourceRows ∧
    zeroSourceRows = [bad.a.initial,lastZero.2] ∧
    zeroCoreTrace = (coreRows zero.program zeroIRRows).reverse ∧
    bad.FirstYield bad.start lastZero :=
  ⟨by kernel_rfl,by decide +kernel,by decide +kernel,bad.a.mapped,bad.a.aligned,
    congrArg (List.cons bad.a.initial) zeroRows.2.2.1,rfl,yieldZero⟩

/-- The declaration span in the Rust request differs from the written
    reference in the source occurrence. Both identify the same slot. -/
theorem zeroRequest :
    zero.requests = [⟨"State::read_back",0,0,"write_read.spock",1821,1885⟩] ∧
    ZeroTranslation.src.1.invariants[0]? = some zeroOcc ∧
    ZeroTranslation.src.1.reads (.predicateFalse 0) = some (.invariant zeroOcc) ∧
    SourceSem.namesSlot zero.graph zero.id.model (.predicateFalse 0) (.request 0) = true := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

theorem zeroReplayIR : Replay bad.a.ir 0 zeroIRRows ∧ ¬ Lowering.IRSafe bad.a.ir :=
  replay_ok (by decide +kernel)

theorem zeroReplayProduction : NamedFailure bad.prod zeroCoreTrace 0 :=
  Witness.replayNamedInvC_sound (by decide +kernel)

theorem zeroReplayProjected : Finite.Certified bad.e.core
    (.failure (.invariant 0 0 "State" "read_back") zeroCoreTrace) :=
  Finite.certify bad.e.core _ bad.e.ready (by decide +kernel)

theorem checkedReport :
    SourceSem.checkReported zero.graph zero.id.model zeroSourceRows (.predicateFalse 0) = true := by
  decide +kernel

theorem zeroReported :
    FiniteViolation limits zero.graph zero.id.model zero.options zeroSourceRows (.predicateFalse 0) ∧
    SourceSem.EngineNames zero.graph zero.id.model zeroSourceRows (.predicateFalse 0) ∧
    SourceSem.Outcome.Agrees zero.graph zero.id.model ZeroTranslation.src.1 ∧
    ZeroTranslation.src.1.reads (.predicateFalse 0) = some (.invariant zeroOcc) :=
  source_reported (call := zero.call) (f := .predicateFalse 0)
    (why := .invariant zeroOcc) zeroAgreement.unrecorded
    zeroProjection.original (by decide +kernel) zeroRequest.2.2.1 checkedReport

/-- A direct counterexample. No simulation hypothesis or failed proof
    participates in the verdict. -/
theorem zeroViolation :
    Anchored bad ZeroTranslation.src.1 ∧
    bad.a.layout.handler = "Zero" ∧ bad.a.tags.handlerId = 3 ∧
    zero.answer = .invariant "State::read_back" [bad.a.first,lastZero.1] ∧
    zero.requests = [⟨"State::read_back",0,0,"write_read.spock",1821,1885⟩] ∧
    readRows zero bad.a.layout bad.a.tags zeroIRRows = some zeroSourceRows ∧
    Aligned bad.a zeroIRRows (coreRows zero.program zeroIRRows) zeroSourceRows ∧
    bad.FirstYield bad.start lastZero ∧
    ZeroTranslation.src.1.invariants[0]? = some zeroOcc ∧
    ZeroTranslation.src.1.reads (.predicateFalse 0) = some (.invariant zeroOcc) ∧
    SourceSem.namesSlot zero.graph zero.id.model (.predicateFalse 0) (.request 0) = true ∧
    Replay bad.a.ir 0 zeroIRRows ∧ ¬ Lowering.IRSafe bad.a.ir ∧
    NamedFailure bad.prod zeroCoreTrace 0 ∧
    Finite.Certified bad.e.core (.failure (.invariant 0 0 "State" "read_back") zeroCoreTrace) ∧
    zeroSourceRows = [bad.a.initial,lastZero.2] ∧
    SourceSem.Violation zero.graph zero.id.model zeroSourceRows.reverse (.predicateFalse 0) ∧
    SourceSem.EngineNames zero.graph zero.id.model zeroSourceRows (.predicateFalse 0) ∧
    FiniteViolation limits zero.graph zero.id.model zero.options zeroSourceRows (.predicateFalse 0) :=
  ⟨anchoredZero,zeroInput.handler,zeroInput.tag,zeroRows.1,zeroRequest.1,
    bad.a.mapped,bad.a.aligned,yieldZero,zeroRequest.2.1,
    zeroReported.2.2.2,zeroRequest.2.2.2,zeroReplayIR.1,zeroReplayIR.2,
    zeroReplayProduction,zeroReplayProjected,capturedTrace.2.2.2.2.2.1,
    SourceSem.replay_violation (SourceSem.checkReported_sound checkedReport).1,
    zeroReported.2.1,zeroReported.1⟩

run_cmd do
  audit [``capturedTrace, ``zeroRequest, ``zeroReplayIR, ``zeroReplayProduction,
    ``zeroReplayProjected, ``checkedReport, ``zeroReported, ``zeroViolation]
  IO.println "PASS direct zero replay and exact reported predicate only, no issuance"

end F0029.RustSearch.ReadBack.Tests

import RustSearchVerify

/-! Unsigned downstream reading for statement review. The witness is the
    projection of this packet, even when different requests name the same
    declaration. Neither verification nor a translation is a hypothesis. -/
namespace F0029.RustSearch.Run
open B0.V1
set_option Elab.async false
set_option maxRecDepth 32768

private theorem projectedBinding {p : Packet} {b : _root_.Scope.Binding} {r : Result}
    {s : _root_.Scope.Receipt SourceSem.Val} (h : project p b r = some s) : s.binding = b := by
  unfold project at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  all_goals grind

theorem sourceReading :
    CertifiedRun.continuationFree capture.1.program = true ∧
    ∃ s : _root_.Scope.Receipt SourceSem.Val, project capture.1 s.binding capture.2 = some s ∧
      ∃ result, summary capture.2 = some result ∧
      Certifies "vrai.b0-source/1" capture.1.graph capture.1.call
        (sites capture.1) result s ∧
      SourceSem.Outcome.Agrees capture.1.graph capture.1.call.model s.binding ∧
      (match result with
       | .closure _ => SourceSem.Safe capture.1.graph capture.1.call.model
       | .invariant .. => ¬ SourceSem.Safe capture.1.graph capture.1.call.model) := by
  obtain ⟨_,_,_,_,a,_,_,s,mapped,result,reported,h⟩ := verified.source
  have binding := projectedBinding mapped
  exact ⟨verified.eligible,s,by rw [binding,mapped],result,reported,h,h.agrees,h.source⟩

#print axioms sourceReading
run_cmd Induction.audit ``sourceReading
end F0029.RustSearch.Run

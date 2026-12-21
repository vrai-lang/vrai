import RustScalarAlign

namespace F0029.RustSearch.Kernel
open Pipeline.Surface Scalar
set_option Elab.async false
set_option maxRecDepth 32768

theorem established : Established capture.1 capture.2.2 := by
  have ok := Scalar.ok
  unfold translation at ok
  cases full : Tr.trFull finalState with
  | error => simp [full,Except.toOption] at ok
  | ok t =>
    cases disc : Tr.disciplineOf finalState (SurfaceErase.file chosen.file.ast) capture.1.id.model with
    | error => simp [full,disc,Except.toOption] at ok
    | ok u =>
      cases ha : align capture.1 finalState t admitted produced with
      | error => simp [full,disc,ha,Except.toOption] at ok
      | ok v =>
        cases u
        cases v
        have same : t.model.M = capture.2.1 := by
          simpa [full,disc,ha,Except.toOption] using ok
        obtain ⟨s,plain⟩ := Plain.acceptance
        exact checked.establish plain Scalar.accepted
          (Tr.accept_iff.mpr ⟨chosen.file,finalState,chosen.found,Scalar.accepted,full,disc⟩)
          same (inventoryOf ha)

#print axioms established
run_cmd Induction.audit ``established
end F0029.RustSearch.Kernel

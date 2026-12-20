import FamilyFullTr
import FamilyFrontRun

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem acceptedFull (n : Nat) (pos : 0 < n) :
    Tr.accept (graphAt n) request.2 = .ok (familyFull n) := by
  obtain ⟨s,c,_,full⟩ := translatedFull n pos
  exact accept_plain (entry := rootFile (labels n)) (by kernel_rfl) c.check full c.effects

theorem acceptedAnchor :
    Tr.accept request.1 request.2 = .ok (familyFull header.labels.length) := by
  have anchor := acceptedFull header.labels.length (of_decide_eq_true (by kernel_rfl))
  rw [original] at anchor
  exact anchor

theorem requestAgreement (n : Nat) (pos : 0 < n) :
    ∃ s t, Check.checkModelInfo (graphAt n) request.2 true false =
        .ok ({invariants := [key goalRef],deadlock := header.deadlock},s) ∧
      Tr.accept (graphAt n) request.2 = .ok t ∧
      t.invNames = (generatedTm.map fun _ => typesName).toList ++ [goalHeader.2.name.text] ∧
      t.model.M.invs = (generatedTm.toList ++ [goalTm n]).map (·.e) ∧
      t.inductiveInv.map (·.map (·.e)) = some (generatedTm.toList.map (·.e)) ∧
      t.model.M.deadlock = header.deadlock ∧ t.model.M.plain = true := by
  obtain ⟨s,c⟩ := components n pos
  refine ⟨s,familyFull n,?_,acceptedFull n pos,rfl,rfl,rfl,rfl,rfl⟩
  rw [c.check,onlyRequest]
  rfl

#print axioms acceptedFull
run_cmd audit ``acceptedFull
#print axioms acceptedAnchor
run_cmd audit ``acceptedAnchor
#print axioms requestAgreement
run_cmd audit ``requestAgreement
end F0029.Induction.Run

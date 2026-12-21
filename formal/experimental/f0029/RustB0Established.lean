import RustSearchProjection
import B0Complete

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem projections : ∃ st t,
    checkModel capture.1.graph capture.1.id.model true = .ok st ∧ Tr.trFull st = .ok t ∧
    t.model.M = capture.2.1 ∧ AlignmentCases (fun rs sites b =>
      align {capture.1 with requests := rs, sites} st t b produced) := by
  obtain ⟨st,t,record,tr,_,same,tests⟩ := recordedProjections
  exact ⟨st,t,record,tr,same,tests⟩

def inB0 (p : Packet) : Bool :=
  match B0.classify B0.installed p.graph p.id.model with
  | .ok _ => true
  | .excluded _ => false

theorem productionB0 {p : Packet} (plain : B0.Plain p.graph p.id.model)
    (eligible : inB0 p = true) :
    ∃ q a, B0.SpecB0 p.graph p.id.model q ∧ B0.Within B0.installed q ∧
      B0.elaborate p.graph p.id.model = .ok a ∧ B0.Built q a := by
  unfold inB0 at eligible
  split at eligible
  next q e =>
    obtain ⟨spec,within⟩ := B0.classify_ok.mp e
    obtain ⟨a,ok,built⟩ :=
      B0.language_guarantee.complete _ _ _ plain spec (B0.installed_language within)
    exact ⟨q,a,spec,within,ok,built⟩
  · contradiction

theorem eligibleB0 : inB0 capture.1 = true := by decide +kernel

theorem established : Established capture.1 capture.2.2 := by
  obtain ⟨_,a,_,_,_,built⟩ := productionB0 Plain.acceptance eligibleB0
  obtain ⟨_,accepted⟩ := built.ordinary
  obtain ⟨st,t,record,translated,same,tests⟩ := projections
  have eq := Except.ok.inj (record.symm.trans built.recording)
  subst st
  have eq := Except.ok.inj (translated.symm.trans built.translated)
  subst t
  exact checked.establish accepted built.front built.accepted same (inventoryOf tests.1)

#print axioms productionB0
#print axioms eligibleB0
#print axioms projections
#print axioms established
run_cmd Induction.audit ``established
end F0029.RustSearch.Kernel

import FamilyStampCases

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

/-- The edited source has exactly one initial candidate. It has two
successors, no evaluation faults and a true user predicate. -/
theorem onlyBoundFails :
    let m := familyModel 2
    let v := waitingAt 2
    m.evA (fun _ => none) m.init = ([v],false) ∧
    Reachable m.Init m.Next v ∧
    (m.evA (Model.env v) m.next).1.length = 2 ∧
    (m.evA (Model.env v) m.next).2 = false ∧
    m.invs = [stampTest.e,(goalTm 2).e] ∧
    m.ev (Model.env v) stampTest.e = .ok (.bool false) ∧
    m.ev (Model.env v) (goalTm 2).e = .ok (.bool true) := by
  have start : (familyModel 2).evA (fun _ => none) (familyModel 2).init =
      ([waitingAt 2],false) := by
    change evalActionM Surface.elabCfg (fun _ => none) (initialAction 2).a = _
    rw [initialOutcomes]
    kernel_rfl
  refine ⟨start,.init ?_,by kernel_rfl,by kernel_rfl,rfl,by kernel_rfl,by kernel_rfl⟩
  unfold Model.Init
  rw [start]
  exact .head _

theorem mutantUnsafe : Surface.ElabUnsafe (Surface.Tr.Frontend.tr raw.1) "workers" := by
  have sel : raw.2 = "workers" := by kernel_rfl
  have anchor : header.labels.length = 2 := by kernel_rfl
  have meaning := originalMeaning
  rw [sel,anchor] at meaning
  refine ⟨_,meaning,rfl,?_⟩
  change ¬ Safe (familyModel 2)
  intro safe
  obtain ⟨_,path,_,_,_,bad,_⟩ := onlyBoundFails
  have holds := (safe.2 _ path).2.1 stampTest.e (.head _)
  rw [bad] at holds
  contradiction

#print axioms onlyBoundFails
run_cmd audit ``onlyBoundFails
#print axioms mutantUnsafe
run_cmd audit ``mutantUnsafe
end F0029.Induction.Run

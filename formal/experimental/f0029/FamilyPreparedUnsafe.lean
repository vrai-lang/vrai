import FamilyPreparedCases

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

theorem earlyGuard : waitsForVotes = false := by kernel_rfl

theorem prematureTrace :
    let m := familyModel 3
    let v := starting 3
    let u := prematureState
    m.evA (fun _ => none) m.init = ([v],false) ∧
    m.invs.map (m.ev (Model.env v)) = List.replicate 4 (.ok (.bool true)) ∧
    (m.evA (Model.env v) m.next).1.head? = some u ∧
    (m.evA (Model.env v) m.next).2 = false ∧
    Reachable m.Init m.Next u ∧
    m.invs.map (m.ev (Model.env u)) =
      [.ok (.bool true),.ok (.bool false),.ok (.bool true),.ok (.bool true)] := by
  have start : (familyModel 3).evA (fun _ => none) (familyModel 3).init =
      ([starting 3],false) := initialOutcomes 3
  have first : ((familyModel 3).evA (Model.env (starting 3)) (familyModel 3).next).1.head? =
      some prematureState := by kernel_rfl
  refine ⟨start,by kernel_rfl,first,by kernel_rfl,Reachable.step (s := starting 3) (.init ?_) (.inl ?_),
    prematureReadings.2.1⟩
  · unfold Model.Init
    rw [start]
    exact .head _
  · exact List.mem_of_mem_head? first

theorem prematureUnsafe : Surface.ElabUnsafe (Surface.Tr.Frontend.tr raw.1) "three_rms" := by
  have sel : raw.2 = "three_rms" := by kernel_rfl
  have anchor : header.labels.length = 3 := by kernel_rfl
  have meaning := originalMeaning
  rw [sel,anchor] at meaning
  refine ⟨_,meaning,rfl,?_⟩
  change ¬ Safe (familyModel 3)
  intro safe
  obtain ⟨_,_,_,_,path,_⟩ := prematureTrace
  have holds := (safe.2 _ path).2.1 (preparedTm 3).e (List.Mem.tail _ (.head _))
  rw [prematureReadings.2.2] at holds
  contradiction

#print axioms earlyGuard
run_cmd audit ``earlyGuard
#print axioms prematureTrace
run_cmd audit ``prematureTrace
#print axioms prematureUnsafe
run_cmd audit ``prematureUnsafe
end F0029.Induction.Run

import InstanceCallCase
import InstanceScheduleTypes

namespace F0029.Instance.Case
open _root_.Surface Schedule
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false

def keys := constants.map Prod.fst
def annotations := constants.map (column (Fields.ids book))
def pendingValues := annotations.foldl Schedule.install declared

theorem listOrder : declared.constOrder = keys := by
  rw [assigned.built.frame,definitions.frame]
  rfl

theorem typeSweep : Walk readType keys declared pendingValues := by
  have actual : ∀ k, declared.consts.get? k = constants.reverse.lookup k := by
    rw [assigned.built.frame,definitions.frame]
    exact bindings.exact
  have agree : constants.map (fun r => constants.reverse.lookup r.1) =
      constants.map (fun r => some r.2) := by kernel_rfl
  have valid : constants.map (fun r => (r.2.unit,Columns.read (Fields.ids book) 8 r.2.item.ty)) =
      constants.map (fun r => (0,some (column (Fields.ids book) r).2)) := by kernel_rfl
  refine sweepTypes (Schedule.scope assigned) (by rw [assigned.built.frame,definitions.frame]; rfl)
    bindings.unique ?_
  intro r hr
  obtain ⟨here,read⟩ := Prod.mk.inj (List.map_inj_left.mp valid r hr)
  refine ⟨(actual _).trans (List.map_inj_left.mp agree r hr),?_,here,read⟩
  rw [assigned.built.frame,definitions.frame]
  change ({} : Std.HashMap String Check.Ty).get? r.1 = none
  simp

theorem typeAt (k : String) : pendingValues.constTys.get? k = annotations.reverse.lookup k :=
  Schedule.lookup _ _ k (by rw [assigned.built.frame,definitions.frame]; rfl)

#print axioms typeSweep
run_cmd Induction.audit ``typeSweep
run_cmd Induction.audit ``typeAt
end F0029.Instance.Case

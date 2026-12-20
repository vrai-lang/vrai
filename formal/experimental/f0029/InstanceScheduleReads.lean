import InstanceScheduleDone
import InstanceScheduleOutput

namespace F0029.Instance.Case
open _root_.Surface Schedule
open Family.Decl (slot)
open Pipeline.Surface.Tr (Cx)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem finalTypes (k : String) :
    finalState.constTys.get? k = annotations.reverse.lookup k := typeAt k

theorem freshLog : Schedule.Clear pendingValues := by
  unfold pendingValues
  rw [Schedule.frame,assigned.built.frame,definitions.frame]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reads {cx : Cx} (same : cx.st = finalState) (p : Span) :
    cx.tyAtRec 0 p = (Schedule.types proof.after).lookup (slot p) ∧
    cx.resAtRec 0 p = (Schedule.names proof.after).lookup (slot p) ∧
    cx.wantAtRec 0 p = none :=
  freshLog.read proof.after same p

theorem allTypes {cx : Cx} (same : cx.st = finalState) :
    ∀ w ∈ proof.after, cx.tyAtRec 0 w.pos = some w.type ∧ cx.wantAtRec 0 w.pos = none := by
  have all : proof.after.map (fun w => (Schedule.types proof.after).lookup (slot w.pos)) =
      proof.after.map (fun w => some w.type) := by kernel_rfl
  intro w hw
  have atSite := reads same w.pos
  exact ⟨atSite.1.trans (List.map_inj_left.mp all w hw),atSite.2.2⟩

theorem allPaths {cx : Cx} (same : cx.st = finalState) :
    ∀ u ∈ proof.after.filterMap Write.use, cx.resAtRec 0 u.1 = some u.2 := by
  let paths := proof.after.filterMap Write.use
  have all : paths.map (fun u => (Schedule.names proof.after).lookup (slot u.1)) =
      paths.map (fun u => some u.2) := by kernel_rfl
  intro u hu
  exact (reads same u.1).2.1.trans (List.map_inj_left.mp all u hu)

theorem atRoot {cx : Cx} (same : cx.st = finalState) :
    ∀ i ∈ requests, cx.tyAtRec 0 i.value.sp = some i.type ∧ cx.wantAtRec 0 i.value.sp = none := by
  have all : requests.map (fun i => (Schedule.types proof.after).lookup (slot i.value.sp)) =
      requests.map (fun i => some i.type) := by kernel_rfl
  intro i hi
  have atSite := reads same i.value.sp
  exact ⟨atSite.1.trans (List.map_inj_left.mp all i hi),atSite.2.2⟩

-- Drop the earliest resolved path after all later expressions have run.
def firstUse := (proof.after.reverse.findSome? Write.use).get (by kernel_rfl)

theorem rejectLoss :
    finalState.resAt.get? (slot firstUse.1) = some firstUse.2 ∧
    Check.defineConsts.run declared ≠
      .ok ([],dropName finalState firstUse.1) := by
  have keep : finalState.resAt.get? (slot firstUse.1) = some firstUse.2 :=
    (recordedNames freshLog.res proof.after (slot firstUse.1)).trans (by kernel_rfl)
  exact ⟨keep,loss constantPass keep⟩

#eval (keys,proof.after.length,(Schedule.names proof.after).length)
#print axioms reads
#print axioms rejectLoss
run_cmd Induction.audit ``allTypes
run_cmd Induction.audit ``allPaths
run_cmd Induction.audit ``atRoot
run_cmd Induction.audit ``finalTypes
run_cmd Induction.audit ``rejectLoss
end F0029.Instance.Case

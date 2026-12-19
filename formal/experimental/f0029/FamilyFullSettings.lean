import FamilyModelTr
import Pipeline.Surface.Tr.Full

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

theorem noRankings {s : Check.St} (r : Settings s) :
    trRankings s stateShape = .ok [] := by
  simp only [trRankings,r.rankings]
  rfl

theorem noTemporal {s : Check.St} (r : Settings s) :
    propsOf s stateShape = ([],[]) := by
  rw [propsOf,r.temporal]
  rfl

theorem noIgnored {s : Check.St} (r : Settings s) :
    ignoredOf s true [] = [] := by
  obtain ⟨xs,h⟩ := r.entries
  rw [ignoredOf,h]
  kernel_rfl

theorem recordedName {n s} (c : Components n s) :
    refName s goalRef.expr = .ok "recorded" := by
  rw [refName,c.reference]
  rfl

theorem originalRequest :
    header.invs.map key = ["State::recorded"] ∧ header.deadlock = true ∧
    request.2 = "workers" ∧ route.state = "State" :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms originalRequest
run_cmd audit ``originalRequest
#print axioms recordedName
run_cmd audit ``recordedName
end F0029.Induction.Run

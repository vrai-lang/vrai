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

theorem goalName {n s} (c : Components n s) :
    refName s goalRef.expr = .ok goalHeader.2.name.text := by
  rw [refName,c.reference]
  rfl

#print axioms goalName
run_cmd audit ``goalName
end F0029.Induction.Run

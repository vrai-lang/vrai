import ProductionExports
import ProductionControls
import ActionReplay

namespace B1.V1.Production.Exports
open F0029 Receiver Actions.Exports

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option pp.maxSteps 100

-- Separate reduction controls force the actual producer and emitted
-- predicates. No theorem used by complete depends on these values.
def output (s : Sample) := Machine.produce (graph s) (cmd s).model

def view (s) := (output s).map fun k =>
  (k.source.plan.methods.map Machine.Function.key, k.source.frame.header.invs.map (·.member.text),
    k.source.index 0, k.model.invs.length,k.load,k.model.deadlock)

def observedAt (s : Sample) (v : TypedTLA.Val) :=
  (output s).map fun k => k.model.invs.map (k.model.ev (Pipeline.Model.env v))

def initial (s : Sample) :=
  (output s).map fun k => k.model.evA (fun _ => none) k.model.init

theorem tables :
    view .jugs = some (["not_solved"],["not_solved"],1,2,.ready,true) ∧
    view .reservoir = some (["unused","level"],["level","level"],1,3,.ready,true) :=
  ⟨by rfl',by rfl'⟩

theorem startRows :
    initial .jugs = some ([value (jug 0 0)],false) ∧
    initial .reservoir = some ([value (bin 1 false 2)],false) :=
  ⟨by rfl',by rfl'⟩

theorem slots :
    observedAt .jugs (value (jug 4 3)) = some [.ok (.bool true),.ok (.bool false)] ∧
    observedAt .reservoir (value (bin 4 true 2)) =
      some [.ok (.bool false),.ok (.bool true),.ok (.bool true)] ∧
    observedAt .reservoir (value (bin 1 true 6)) =
      some [.ok (.bool false),.ok (.bool false),.ok (.bool false)] :=
  ⟨by rfl',by rfl',by rfl'⟩

theorem errors (b : Bool) :
    (Machine.produce (Controls.sample b) Controls.cmd.model).map (fun k =>
      (k.source.index 0, k.model.invs.map (k.model.ev (Pipeline.Model.env (.int 1))))) =
    some (0,[.ok (.bool false),.err,.ok (.bool false)]) := by
  cases b <;> rfl'

end B1.V1.Production.Exports

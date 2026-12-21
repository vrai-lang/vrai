import ProductionStart
import ActionExports

namespace B1.V1.Production.Exports
open F0029 Actions.Exports Receiver

theorem ready (s : Sample) :
    ∃ k, Machine.produce (graph s) (cmd s).model = some k ∧ Finite.ready k = true ∧
      ∃ u fr σ p ts, ∃ d : Plan (graph s) (cmd s) (original s) (candidate s) u fr σ p ts,
        k.source = d.source ∧ Equations (c := cmd s) (original s) (candidate s) fr p k ∧
        k.model.evA (fun _ => none) k.model.init = ([value σ],false) ∧
        ∃ l, Bridge.Pairing fr σ l p.methods [] k.source.plan.init k.source.plan.next :=
  starts (formed s).1 (formed s).2

end B1.V1.Production.Exports

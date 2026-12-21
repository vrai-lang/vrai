import ProductionChecked
import ActionExports

namespace B1.V1.Production.Exports
open F0029 Actions.Exports

-- The only sample lemma is the classifier reading. No load computation,
-- witness for resolveInput, or predicate/arm derivation is supplied.
theorem complete (s : Sample) :
    ∃ k, Machine.produce (graph s) (cmd s).model = some k ∧
      Produced (graph s) (cmd s) (original s) (candidate s) k :=
  produce (formed s).1 (formed s).2

end B1.V1.Production.Exports

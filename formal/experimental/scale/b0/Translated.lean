import CoreJoin
import CoreBind
import Loaded

namespace F0029.Indexed.Sample
open Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem exactModel : planCore.1 = produced.val.model := by decide +kernel
theorem orderedTree : (Tree.ofList data).toList = data := by
  rw [← exactOrder, exactTree]

theorem translated : Finite.accepts inputs.core (.closure (Tree.ofList data)) = true := by
  have same : inputs.core = produced.val :=
    Option.some.inj (inputs.produced.symm.trans produced.property)
  change checkTree inputs.core.model (Tree.ofList data) = true
  rw [same, ← exactModel, ← exactOrder, exactTree]
  exact Certificate.checkList _ _ globalCheck coreAll

#print axioms exactModel
#print axioms orderedTree
#print axioms translated
end F0029.Indexed.Sample

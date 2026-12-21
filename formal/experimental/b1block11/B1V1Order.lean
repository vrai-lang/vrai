import RustSearchValidation
import Lean.Compiler.CSimpAttr

namespace B1.V1.Scheduled.Cover
open F0029 Pipeline

-- RustSearchValidation registers its private ordered_eq with csimp.
-- Retrieve that proof by the public function name. The kernel checks
-- its exact type here, including the comparison and direction.
theorem ordered_eq : RustSearch.ordered =
    fun xs => xs.mergeSort (fun a b => a.cmp b != .gt) := by
  exact by_elab
    let some rule := (Lean.Compiler.CSimp.ext.getState (← Lean.getEnv)).map.find? ``RustSearch.ordered
      | throwError "missing registered ordering theorem"
    return Lean.mkConst rule.thmName

theorem permutation {data : List TypedTLA.Val} {tree : VTree}
    (exactTree : tree.toList = RustSearch.ordered data) : tree.toList.Perm data := by
  rw [exactTree, ordered_eq]
  exact List.mergeSort_perm data _

#print axioms permutation
end B1.V1.Scheduled.Cover

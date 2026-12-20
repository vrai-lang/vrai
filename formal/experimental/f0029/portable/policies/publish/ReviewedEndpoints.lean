import PortableGraph
import ProductionEndpoints

namespace F0029.Induction.Run
open Pipeline.Surface

def expectedFamily : Prop := ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

example : expectedExport := checkedExport
theorem reviewedFamily : expectedFamily := checkedPublish
#print axioms checkedExport
#print axioms checkedPublish

end F0029.Induction.Run

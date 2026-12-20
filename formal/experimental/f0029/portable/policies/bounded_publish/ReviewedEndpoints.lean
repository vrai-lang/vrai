import PortableGraph
import BoundedEndpoints

namespace F0029.Induction.Run
open Pipeline.Surface

def expectedFamily : Prop := ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

example : expectedExport := checkedExport
theorem reviewedFamily : expectedFamily := checkedBounded
#print axioms checkedExport
#print axioms checkedBounded

end F0029.Induction.Run

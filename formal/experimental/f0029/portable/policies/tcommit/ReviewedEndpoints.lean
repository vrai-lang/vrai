import PortableGraph
import TcommitEndpoints

namespace F0029.Induction.Run
open Pipeline.Surface

def expectedFamily : Prop := ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms"

example : expectedExport := checkedExport
theorem reviewedFamily : expectedFamily := checkedCommit
#print axioms checkedExport
#print axioms checkedCommit

end F0029.Induction.Run

import SemQuote
import F0Discharge

namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

elab "corpus_graph%" : term => do quoteGraph (← IO.FS.readFile "corpus.json")

def corpus : Surface.Graph := corpus_graph%

#time theorem corpus_safe : Safe corpus "first" := by prove_scalar

-- Outside the range the generated slot fails before the requested upper
-- bound. At MAX the checked addition faults before remainder can reduce it.
theorem corpus_controls :
    (match load corpus "first" with
     | .ready c _ => decide (
         preds c (row (-1)) = [.verdict .fails, .verdict .holds] ∧
         diagnose c (row (-1)) = .ok (some (.predicateFalse 0)) ∧
         diagnose c (row maxI64) = .ok (some .stepFault))
     | _ => false) = true := by
  decide +kernel

end F0

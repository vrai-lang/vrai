import TupleDischarge
import LedgerPilot
import F0Corpus
namespace TupleProof
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

#time theorem direct : Safe (F0.graph .direct) "probe" := by prove_tuple
#time theorem methods : Safe (F0.graph .methods) "probe" := by prove_tuple

def stronger : List Test := [.bounds 0 0 2, .omit 0 1]

#time theorem directStrong : Safe (F0.graph .direct .weak) "probe" := by
  prove_tuple_with (some stronger)
#time theorem methodsStrong : Safe (F0.graph .methods .weak) "probe" := by
  prove_tuple_with (some stronger)
#time theorem corpus : Safe F0.corpus "first" := by prove_tuple

def credit (n : Int) : List Test := [.sum 0 1 n, .lower 0 0, .lower 1 0]

#time theorem small : Safe Ledger.small "conserved" := by prove_tuple_with (some (credit 2))
#time theorem million : Safe Ledger.million "conserved" := by
  prove_tuple_with (some (credit 1000000))

end TupleProof

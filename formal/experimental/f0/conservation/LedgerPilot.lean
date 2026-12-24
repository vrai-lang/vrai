import LedgerDischarge
import SemQuote

namespace Ledger
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

elab "ledger_graph% " file:str : term => do quoteGraph (← IO.FS.readFile file.getString)

def small : Surface.Graph := ledger_graph% "ledger.json"

def strengthening (stock : Int) : Candidate := ⟨stock, some 0, some 0⟩

#time theorem small_safe : Safe small "conserved" := by
  prove_ledger (strengthening 2)

def million : Surface.Graph := ledger_graph% "million.json"

#time theorem million_safe : Safe million "conserved" := by
  prove_ledger (strengthening 1000000)

end Ledger

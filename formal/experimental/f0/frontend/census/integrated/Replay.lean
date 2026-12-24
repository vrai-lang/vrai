import SemSystemV2
import Integrated
import SemQuote
import SemCheck

namespace Frontend.Integrated
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A separately supplied trace, final state first. No expectation is consulted.
elab "stock_input%" : term => do SourceSem.quoteGraph (← IO.FS.readFile "stock.json")
def stock : Surface.Graph := stock_input%
def row (free held : Int) : Val :=
  .record "State" ["free","held"] (.cons (.int free) (.cons (.int held) .nil))
def trace := [row 1 0, row 1 1, row 2 0]

#time theorem replay :
    ∃ p, read stock "lost_unit" = .ok p ∧
      SemSystemV2.Violation p.graph "lost_unit" trace (.predicateFalse 0) := by
  let p := ((read stock "lost_unit").toOption.get (by decide +kernel))
  exact ⟨p,rfl,(SemSystemV2.violation_iff (d := p.graph) rfl _ _).mpr (checkViolation_sound (by rfl))⟩

end Frontend.Integrated

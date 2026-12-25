import CanonicalQuote
import CanonicalEngines

namespace F0.Canonical.PCR
open SourceSem
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def subject : Surface.Graph := inputGraph% "pcr_stages.json"
def scope : Coverage := .projected [("fairness",6),("properties",8)]
  [(9,["spock/specs/pcr_clean.spock#main"],["State","as_clean"])]

-- Only the quoted state list crosses the kernel boundary.
deriving instance Lean.ToExpr for Val, Vals
elab "closureCandidate%" : term => do
  let g ← match Lean.Json.parse (← IO.FS.readFile "pcr_stages.json") >>= Surface.decodeGraph with
    | .ok g => pure g
    | .error e => throwError "{e}"
  let .ok c := read g "five" | throwError "selection refused"
  return Lean.toExpr (explore c.ctx 512 c.starts c.starts).eraseDups

def states : List Val := closureCandidate%
theorem size : states.length = 83 := by decide +kernel
#time theorem verified : Safe subject "five" scope :=
  finiteSafe (states := states) (by decide +kernel)
theorem truncated : check subject "five" scope (closure (states.take 1)) = false := by decide +kernel
theorem fullRejected : check subject "five" .full (closure states) = false := by decide +kernel
theorem shifted : accepts subject "five" (.projected [("fairness",5),("properties",8)]
    [(9,["spock/specs/pcr_clean.spock#main"],["State","as_clean"])]) 1 = false := by decide +kernel
theorem omitted : accepts subject "five" (.projected [("fairness",6),("properties",8)] []) 1 =
    false := by decide +kernel

end F0.Canonical.PCR

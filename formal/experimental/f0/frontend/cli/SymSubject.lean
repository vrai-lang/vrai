import SymReport
import SymRead

namespace Job
open F0.V11 F0.V11.Sym F0.V11.Loads SourceStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300

-- Inputs as literals. No start is listed here, and no state is anywhere else.
def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def scope : F0.Canonical.Coverage := coverageOf%
def context : Context := stubOf%
def place : Nat := initOf%
def asked : List Filter := askedOf%

-- The untrusted certificate: the skeleton of the states, the predicates they satisfy, and why.
def hint : Hint := sym% "sym.json" "hint"
def startFrames : List Frame := sym% "sym.json" "startFrames"
def start : Cert Landing := sym% "sym.json" "start"
def startSubs : Subs Landing := sym% "sym.json" "startSubs"
def pick : List Pick := sym% "sym.json" "pick"

-- Only the kernel needs this value. Compiling a broad tree to executable code
-- can exhaust the compiler's recursion depth even when every branch is short.
run_elab do
  let type := Lean.mkConst ``StepCert
  let value ← Lean.Elab.Term.elabTermEnsuringType (← `(sym% "sym.json" "step")) type
  let hints := Lean.ReducibilityHints.regular (Lean.getMaxHeight (← Lean.getEnv) value + 1)
  Lean.addDecl <| .defnDecl { name := `Job.step, levelParams := [], type, value, hints, safety := .safe }

end Job

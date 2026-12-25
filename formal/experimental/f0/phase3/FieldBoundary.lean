import F0Discharge
import SemQuote

namespace F0.Phase3
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

elab "fixture% " path:str : term => do quoteGraph (← IO.FS.readFile path.getString)
def handshake : Surface.Graph := fixture% "handshake.json"
def pair : Surface.Graph := fixture% "pair.json"
def scalar : Surface.Graph := fixture% "scalar.json"

-- The only change from the scalar control is a constant Boolean field.
def candidate : List Test := [.bounds 0 0]

theorem scalar_control : Safe scalar "pair" := by
  prove_scalar_with (some candidate)

-- Check the loaded layout before attributing the refusal to extraction.
-- Neither a failed load nor a failed arithmetic proof satisfies this test.
def refused (g : Surface.Graph) (model : String) (names : List String) : Bool :=
  match load g model with
  | .ready c _ =>
    decide (c.frame.state.fields.map (·.name.text) = names) &&
      (extract c).isNone && (read g model (some candidate)).isNone
  | _ => false

theorem pair_refused : refused pair "pair" ["x", "y"] = true := by decide +kernel
theorem handshake_refused : refused handshake "mc" ["p", "c", "x"] = true := by decide +kernel

#print axioms scalar_control
#print axioms pair_refused
#print axioms handshake_refused
end F0.Phase3

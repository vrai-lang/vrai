import B1Scope
import SurfaceQuote

namespace B1.V1.Tests

def strict (m : String) : Scope.Invocation :=
  ⟨m,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",m),("root",".")]⟩

elab "sourceGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def load (id : String) : IO Surface.Graph := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{id}/graph.json") >>= Surface.decodeGraph)

def malformed := sourceGraph% "doubleNeg"

end B1.V1.Tests

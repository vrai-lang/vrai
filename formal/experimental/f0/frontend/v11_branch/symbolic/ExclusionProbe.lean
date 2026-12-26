import ExclusionCheck
import CanonicalQuote
open F0.V11 Exclusion

def main (args : List String) : IO Unit := do
  let [file, model] := args | throw (.userError "expected graph and model")
  let some ks := results (← graphFile file) model | return ← IO.println "open"
  for (k, b) in ks do IO.println s!"{k.position} {k.index} {b}"

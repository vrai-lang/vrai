import RegionCheck
import CanonicalQuote

open F0.V11 BranchRegion

def main (args : List String) : IO Unit := do
  let [file, model] := args | throw (.userError "expected graph and model")
  let some (place, b) := decideSource (← graphFile file) model | return ← IO.println "open"
  IO.println s!"{place.position} {place.index} {b}"

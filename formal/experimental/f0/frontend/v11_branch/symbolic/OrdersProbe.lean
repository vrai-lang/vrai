import OrdersCheck
import CanonicalQuote
open F0.V11

def main (args : List String) : IO Unit := do
  let [file, model] := args | throw (.userError "expected graph and model")
  let some ks := Orders.checkSource (← graphFile file) model | return ← IO.println "open"
  for k in ks do IO.println s!"{k.position} {k.index}"

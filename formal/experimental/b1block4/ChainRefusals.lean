import PassGraph

namespace B1.V1.Pass.Tests
open Surface
open Example (invocation)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

-- All controls reach the original header. The frozen cost pass sees
-- only previously charged keys. Independently run the lexical pass
-- even when a missing price would short-circuit the classifier.
def refused (g : Graph) (keys : List String) (priced distinct : Bool) : Bool := Id.run do
  let some h := header g invocation | return false
  let fs := globals h.items
  return fs.map (·.name.text) == keys && Lex.distinct keys == distinct &&
    (chargeHelpers fs []).isSome == priced && (costs h).isSome == priced &&
    (Lex.resolveAll (schedule h)).isNone && (classify g invocation).isNone

theorem orderRefusals :
    refused (passGraph% "forward") ["cap","lower"] false true ∧
    refused (passGraph% "selfCycle") ["cap"] false true ∧
    refused (passGraph% "mutual") ["a","cap"] false true := by decide +kernel

-- Duplicate functions and duplicate formals have different key lists.
-- Both can be charged, and both are refused by lexical resolution.
theorem duplicateRefusals :
    refused (passGraph% "duplicateHelper") ["first","first","cap"] true false ∧
    refused (passGraph% "duplicate") ["cap"] true true := by decide +kernel

end B1.V1.Pass.Tests

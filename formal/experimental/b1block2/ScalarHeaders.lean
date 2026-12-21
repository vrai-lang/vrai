import ScalarData
import ScalarAdmission
import ModelCheck

namespace B1.V1.Tests.Headers
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 120

def call := strict "probe"
def reserved := sourceGraph% "ownerSelf"
def reordered := sourceGraph% "order3_4"

-- Baseline failures are separate so that a previously rejected v1
-- owner cannot hide an erroneous success of the broad scope pass.
example : (scope reserved call).isNone = true := by decide +kernel
example : (scope reordered call).isNone = true := by decide +kernel
example : (classify reserved call).isNone = true := by decide +kernel
example : (classify reordered call).isNone = true := by decide +kernel

def check (id : String) (frame expected : Bool) : IO Unit := do
  let g ← load id
  let h := header g call
  let broad := scope g call
  let scalar := classify g call
  let parsed := (Frame.selectInput g "probe").isSome
  let produced := (Machine.produce g "probe").isSome
  let entries := broad.map (fun r => r.layout.binding.invariants.map Scope.OccId.entry)
  unless h.isSome == expected && broad.isSome == expected && scalar.isSome == expected &&
      parsed == frame && produced == expected &&
      entries == (if expected then some [2] else none) do
    throw (IO.userError s!"{id} header={h.isSome} scope={broad.isSome} v1={scalar.isSome} entries={repr entries} frame={parsed} production={produced}")

#eval do
  for owner in ["Self","Bool","Int","Nat","Map","Set","Seq","Option"] do
    check ("owner" ++ owner) true false
  -- The written order is the first permutation with either tail.
  for (width,count) in ([(3,6),(4,24)] : List (Nat × Nat)) do
    for i in [:count] do
      check s!"order{width}_{i}" (i == 0) (i == 0)
  IO.println "All eight reserved owners and all 30 setting permutations checked"

end B1.V1.Tests.Headers

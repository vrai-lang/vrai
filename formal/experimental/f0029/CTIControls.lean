import InductionCTI
import DriverInput

/- Feed the real lost-update selection through the diagnostic checker.
Keep the bad postcondition false while corrupting only the edge. -/
namespace F0029.Induction.CTI
open Machine TypedTLA

def branchControl (name : String) (edge : Candidate) (width : Nat) : IO Unit := do
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"width{width}.json"))
  let g ← IO.ofExcept (_root_.Surface.decodeGraph raw)
  let some c := produce g name | throw (IO.userError "missing branch control")
  unless (c.source.successors edge.pre).1.length == width do
    throw (IO.userError "unexpected control width")
  if width == 16 then
    unless (report c .null edge).isSome && (search c 64).isSome do
      throw (IO.userError "lost the edge at the enumeration limit")
    unless c.source.frame.header.invs.length == 2 &&
        (c.source.observations edge.post)[c.source.index 1]? == some (.ok (.bool true)) do
      throw (IO.userError "expected a true second predicate")
    unless (report c .null {edge with occurrence := 1}).isNone do
      throw (IO.userError "accepted a true in-range predicate")
  else
    unless (search c 64).isNone && (report c .null edge).isNone do
      throw (IO.userError "enumerated a row beyond the successor budget")

def controls : IO Unit := do
  let (g,name) ← input
  let some models := Driver.views g name | throw (IO.userError "missing model views")
  let some c := produce models.requested name | throw (IO.userError "missing control")
  let some strong := produce models.strengthened name | throw (IO.userError "missing strengthening")
  let some edge := search c 64 | throw (IO.userError "no counterexample to induction")
  let some result := report c .null edge | throw (IO.userError "valid edge rejected")
  IO.println result.compress
  unless (search c 0).isNone do throw (IO.userError "ignored empty budget")
  unless (report strong .null edge).isNone do
    throw (IO.userError "accepted a pre-state excluded by the strengthening")
  let .pair (.int _) tail := edge.post | throw (IO.userError "expected counter and tables")
  let corrupt := {edge with post := .pair (.int 17) tail}
  unless decide (c.source.observations corrupt.post = c.source.observations edge.post) do
    throw (IO.userError "corruption changed the failed predicate")
  unless (report c .null corrupt).isNone do throw (IO.userError "accepted impossible transition")
  unless (report c .null {edge with occurrence := 1}).isNone do
    throw (IO.userError "accepted out-of-range predicate")
  branchControl name edge 16
  branchControl name edge 17
  let .pair _ tables := edge.pre | throw (IO.userError "expected pre-state tables")
  for z in [-9223372036854775808, 9223372036854775807] do
    unless (report c .null {edge with pre := .pair (.int z) tables}).isSome do
      throw (IO.userError s!"rejected valid counter {z}")
  for x in [Val.int 9223372036854775808, .int (-9223372036854775809), .bool true] do
    let malformed := {edge with pre := .pair x tables}
    unless failsAt c edge.occurrence malformed.pre malformed.post do
      throw (IO.userError "control must evade predicate and transition checks")
    unless (report c .null malformed).isNone do
      throw (IO.userError s!"accepted malformed counter {repr x}")

#eval controls
end F0029.Induction.CTI

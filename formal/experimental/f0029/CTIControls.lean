import InductionCTI
import DriverInput

/- Feed the real lost-update selection through the diagnostic checker.
Keep the bad postcondition false while corrupting only the edge. -/
namespace F0029.Induction.CTI
open Machine TypedTLA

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
    throw (IO.userError "accepted wrong predicate")

#eval controls
end F0029.Induction.CTI

import CanonicalQuote
import V11Cert
import EmptyInitStatementV11

/-! Per-request initializer proof. Compile before importing any comparison,
release code or search. The quoted values are proposals for kernel equalities. -/
namespace Job
open F0.V11 EmptyInitStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open Lean in
deriving instance ToExpr for Start

open Lean Elab Term in
elab "initialModel%" : term => return toExpr (← IO.FS.readFile "model")

open Lean Elab Term in
elab "initialPlace%" : term => do
  let some pos := expectPosition (← graphFile "graph.json") (← IO.FS.readFile "model")
    | throwError "missing inherited expectation"
  return toExpr pos

open Lean Elab Term in
elab "initialFilters%" : term => do
  let .ok (_, fs) := F0.V11.prepare (← graphFile "graph.json") (← IO.FS.readFile "model")
    | throwError "cannot prepare initializer"
  return toExpr (SourceStatementV11.slots fs)

open Lean Elab Term in
elab "initialStart%" : term => do
  let .ok s := atInit (← graphFile "graph.json") (← IO.FS.readFile "model") Load.ok
    | throwError "did not reach the initializer"
  return toExpr s

theorem initialized : Claim (inputGraph% "graph.json") initialModel% initialPlace% initialFilters% :=
  certify initialStart% kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

end Job

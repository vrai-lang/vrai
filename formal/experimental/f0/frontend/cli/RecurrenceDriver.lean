import Report
import V11RecurrenceQuote
import RecurrenceEvidence

/-! Re-read the source when stating the theorem and again at audit. The
only accepted result is one closed implication at the checked occurrence. -/
namespace RecurrenceDriver
open Lean F0.V11 RecurrenceStatementV11

def details (k : Occurrence) : IO Details := do
  let some d := describe (← Report.source) (← Report.model) k
    | throw (IO.userError "no constrained recurrence scope")
  return d

elab "detailsAt% " pos:num idx:num : term =>
  return toExpr (← details ⟨pos.getNat, idx.getNat⟩)

def report (k : Occurrence) (premise : Premise) : IO Unit := do
  let (left, slots, places) ← details k
  let request ← IO.FS.readFile "request"
  let label := match premise with
    | .unknown => "unknown"
    | .witnessed => "witnessed"
    | .impossible => "impossible"
  let proof := Json.mkObj [("position", k.position), ("index", k.index), ("premise", label),
    ("condition", "each-guard-eventually-always")]
  let entries := places.map fun at_ =>
    let standing := if at_ == k then Json.mkObj [("selected", toJson ["live"])]
      else Json.mkObj [("unsupported", "outside this implication")]
    Json.mkObj [("position", at_.position), ("index", at_.index), ("standing", standing), ("open", toJson (at_ != k))]
  let receipt := Json.mkObj [("statement", Report.Statement.recurrence.name), ("request", request),
    ("conditional_recurrence", proof)]
  let confined := Json.mkObj [("request", request), ("properties", toJson entries)]
  let status := if left.isEmpty then "verified-full-constrained" else "verified-projected"
  let result := Json.mkObj [("status", status), ("engine", "finite"), ("semantics", "v1.1"),
    ("scope", toJson (Report.Scope.mk left slots [])), ("conditional_recurrence", proof),
    ("confined", confined), ("receipt", receipt)]
  IO.FS.writeFile "audited.json" result.compress

end RecurrenceDriver

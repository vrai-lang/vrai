import DriverInput
import InductionSteps
import RecordGenerator
import FamilyReaders

/- Shape diagnostics only. Neither a proposal nor a failed tactic proves safety. -/
namespace F0029.Driver
open Machine Induction Lean

/-- Explain an already failed startsOK. The probe never supplies a proof
or a violation. Row, list occurrence and physical slot are zero based. -/
private def startFailure {g : _root_.Surface.Graph} {name : String}
    (c : Checked g name) (requested : Nat) : String := Id.run do
  let s := c.source
  match c.load with
  | .constantFault key => return s!"constant {key} faulted"
  | .fault i => return s!"assumption[{i}] faulted"
  | .rejected i => return s!"assumption[{i}] is false"
  | .ready => pure ()
  let (rows, fault) := s.initial
  if fault then return "initial action faulted"
  if rows.isEmpty then return "initial action returned no states"
  for row in rows, i in [:rows.length] do
    let tests := s.observations row
    for test in tests, slot in [:tests.length] do
      if Pipeline.isTrue test then continue
      let detail := match test with
        | .ok (.bool false) => "is false"
        | _ => "faulted"
      let place := s!"start[{i}] slot {slot}"
      if slot < s.index 0 then return s!"{place} generated predicate {detail}"
      let k := slot - s.index 0
      let some ref := s.frame.header.invs[k]? | return s!"{place} predicate {detail}"
      let list := if k < requested then s!"invariants[{k}]" else s!"inductive[{k - requested}]"
      return s!"{place} {list} {ref.owner.text}::{ref.member.text} {detail}"
  return "initialization check failed"

def supported (g : _root_.Surface.Graph) (name family : String) : Except String Json := do
  let some v := views g name | throw "selected model or inductive list"
  let some target := produce v.requested name | throw "requested model frame, declarations or typing"
  let some c := produce v.strengthened name | throw "strengthening resolution or typing"
  -- Applicability belongs to the selected strategy. A failed start on
  -- the anchor cannot discharge or mask a family prerequisite.
  if family.isEmpty then
    let row ← Columns.stateColumns c
    Columns.checkColumns (← Columns.claims c row)
    for safety in [true, false] do
      let (code,_) ← Columns.actions safety c
      Columns.checkColumns code
  else
    unless v.auxiliary.isEmpty do throw "additional family strengthening"
    let .ok h := Frame.select g name | throw "family header"
    unless h.carrier.text == family && h.more.isEmpty do
      throw "expected the sole atom carrier"
    let labels := h.labels.map (·.text)
    let stem := ((labels.headD "").dropEnd 1).toString
    unless labels == (List.range labels.length).map (fun i => stem ++ (i+1).repr) do
      throw "expected numbered labels starting at 1"
    unless Parametric.freshLabels g stem do
      throw "a generated family label conflicts with a declaration"
    unless Family.matchesKeys g name (h.invs.map Frame.Ref.key) do
      throw "production selection or invariant occurrences"
    let generate := if h.deadlock then Parametric.Record.generate c else Parametric.generate c
    let _ ← generate false
    let _ ← generate true
  if !startsOK c then
    let reason := startFailure c target.source.frame.header.invs.length
    return Json.mkObj [("outcome",.str "inconclusive"),("reason",.str ("initialization: " ++ reason))]
  return Json.mkObj [("outcome",.str "candidate")]

def probe : IO Unit := do
  let (g,name) ← input
  let result := match supported g name (← IO.FS.readFile "family") with
    | .ok r => r
    | .error e => Json.mkObj [("outcome",.str "unsupported"),("reason",.str e)]
  IO.FS.writeFile "proposal.json" result.compress

#eval probe
end F0029.Driver

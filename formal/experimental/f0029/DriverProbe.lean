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

open _root_.Surface in
private def dispatchGap (body : Block) : Option String := Id.run do
  -- DerivedCalls.branches and DerivedMoves.deriveBranches use one outer
  -- alternatives list. FamilyDispatcher.nextProof has only call0 and call1.
  let .mk [] (.mk (.any [] (.arms arms)) _) _ := body |
    return some "next must have an outer list of alternatives"
  for arm in arms do
    let call := match arm with
      | .mk (.any _ (.block (.mk [] e _))) _ => e
      | e => e
    match call with
    | .mk (.any [] (.arms _)) _ => return some "nested lists of alternatives"
    | .mk (.method _ _ (_ :: _ :: _)) _ => return some "dispatch calls with multiple arguments"
    | _ => pure ()
  return none

/-- Known boundaries of the production proof templates, after structural
admission. Inspect syntax only. A failed derivation is never a shape test. -/
private def productionGap (g : _root_.Surface.Graph) (h : Frame.Header) : Option String := Id.run do
  -- FamilyPasses.selectedTables requires a named or explicit tail, even
  -- when the invariant list is empty.
  if let .plain := h.tail then return some "an explicit invariant list is required"
  let file :: _ := g.files | return none
  let mut first := true
  for item in file.ast.items do
    match item with
    | .fn _ => return some "free functions"
    | .struct s =>
      if s.name.text == h.init.owner.text then
        for field in s.fields do
          match field.ty with
          | .mk (.tuple _) _ => return some "tuple-valued state fields"
          | .mk (.path ⟨[⟨"Int",_⟩],_⟩ []) _ => return some "unbounded Int state fields"
          | _ => pure ()
    | .impl i =>
      for f in i.items do
        -- FamilyActions.remaining drops the first method as the initializer.
        if first && (i.ty.text, f.name.text) != h.init.key then
          return some "the initializer must be the first method"
        first := false
        if (i.ty.text, f.name.text) == h.next.key then
          if let some reason := dispatchGap f.body then return some reason
    | _ => pure ()
  return none

def supported (g : _root_.Surface.Graph) (name family : String) : Except String Json := do
  let some v := views g name | throw "selected model or inductive list"
  let some target := produce v.requested name | throw "requested model frame, declarations or typing"
  let some c := produce v.strengthened name | throw "strengthening resolution or typing"
  -- Applicability belongs to the selected strategy. A failed start on
  -- the anchor cannot discharge or mask a family prerequisite.
  let mut gap := none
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
    gap := productionGap g h
  if !startsOK c then
    let reason := startFailure c target.source.frame.header.invs.length
    return Json.mkObj [("outcome",.str "inconclusive"),("reason",.str ("initialization: " ++ reason))]
  let candidate := Json.mkObj [("outcome",.str "candidate")]
  let some reason := gap | return candidate
  -- Same policy inputs as DriverSelect.summary. Only the installed supervisor
  -- knows which endpoint is required. Structural admission is unchanged.
  return candidate.setObjVal! "production_gap" (Json.mkObj [
    ("reason",.str reason), ("deadlock",toJson target.model.deadlock),
    ("generated",toJson (target.source.index 0)),
    ("assumptions",toJson (target.source.frame.header.assumptions.refs.map (·.id.text)))])

def probe : IO Unit := do
  let (g,name) ← input
  let result := match supported g name (← IO.FS.readFile "family") with
    | .ok r => r
    | .error e => Json.mkObj [("outcome",.str "unsupported"),("reason",.str e)]
  IO.FS.writeFile "proposal.json" result.compress

#eval probe
end F0029.Driver

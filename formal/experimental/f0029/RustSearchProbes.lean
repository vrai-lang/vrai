import RustSearch
import SemCorrupt

/- These probes run only on captures supplied by B3. They make no search,
   never write a claim, and keep the expected verdict out of the checker. -/
namespace F0029.RustSearch.Controls
open Lean
open SourceSem.Outcome.Corrupt (mutants refusals)

def expectRejected (what : String) (result : Except String Result) : Except String Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw s!"accepted corrupted evidence: {what}"

def checkOmission (p : Packet) (a : Links p) (xs : List SpockIR.Val) : Except String Unit := do
  let some ss := sourceRows p.program xs | throw "omission damaged row encoding"
  if let .ok () := CertifiedRun.cover a.ir xs then throw "IR accepted incomplete cover"
  let tree := Pipeline.Tree.ofList (ordered (coreRows p.program xs))
  if Finite.accepts a.core (.closure tree) then throw "F0029 accepted incomplete cover"
  if SourceSem.checkSafe p.graph p.id.model ss then throw "source accepted incomplete cover"

def checkSkip (p : Packet) (a : Links p) (xs : List SpockIR.Val) : Except String Unit := do
  let some ss := sourceRows p.program xs | throw "skipped edge damaged row encoding"
  let tr := traceOf p xs
  if replayB a.ir 0 xs then throw "IR accepted skipped edge"
  if Pipeline.Witness.replayNamedInvC a.translation.model.M tr 0 then
    throw "production translation accepted skipped edge"
  if Finite.accepts a.core (.failure (.invariant 0 0 "State" "no_lost_update") tr) then
    throw "F0029 accepted skipped edge"
  if SourceSem.checkReplay p.graph p.id.model ss (.predicateFalse 0) then
    throw "source accepted skipped edge"

/-- Use the checked occurrence, physical slot and chronological rows from the
    capture. Require the unmodified receipt to pass before trying any mutant. -/
def checkB2Receipt (g : _root_.Surface.Graph) (call : _root_.Scope.Invocation)
    (b : _root_.Scope.Binding) (i slot : Nat) (ss : List SourceSem.Val) :
    Except String Nat := do
  let some occ := b.invariants[i]? | throw "missing reported occurrence"
  let r : _root_.Scope.Receipt SourceSem.Val :=
    ⟨b, .failure (.predicateFalse slot) (.invariant occ) ss⟩
  unless r.accepts limits g call (SourceSem.Outcome.evidence g call.model b) do
    throw "original B2 source receipt rejected"
  let count := (mutants r).length
  if count != 39 then throw s!"unexpected B2 mutation count ({count})"
  let accepted := refusals limits g call r
  unless accepted.isEmpty do throw s!"accepted B2 receipt mutations: {accepted}"
  return count

def exercise (role : String) (p : Packet) : Except String Nat := do
  let result ← inspect p
  let a ← prepare p
  let count ← match role, result, p.answer with
  | "one_proc", .closure 3, .closure xs => do
    -- Rebalance the count. A length mismatch alone must not explain rejection.
    for i in [:xs.length] do
      let rest := xs.eraseIdx i
      checkOmission p a rest
      expectRejected s!"cover minus {i}"
        (inspect {p with answer := .closure rest, distinct := rest.length})
    expectRejected "pass as replay" (inspect {p with
      answer := .invariant "State::no_lost_update" xs
      observed := {p.observed with exit := 12, origin := some p.id}})
    pure 0
  | "two_procs", .invariant "State::no_lost_update" i slot 5, .invariant key rows => do
    unless i == 0 && slot == 0 do throw "unexpected B2 occurrence or slot"
    for i in [1:4] do
      checkSkip p a (rows.eraseIdx i)
      expectRejected s!"skipped step {i}" (inspect {p with answer := .invariant key (rows.eraseIdx i)})
    expectRejected "substituted declaration"
      (inspect {p with answer := .invariant "State::terminated" rows})
    expectRejected "reversed trace" (inspect {p with answer := .invariant key rows.reverse})
    let other := if p.id.run.startsWith "0" then "1" else "0"
    let run := other ++ (p.id.run.drop 1).toString
    expectRejected "foreign origin" (inspect {p with
      observed := {p.observed with origin := some {p.id with run}}})
    expectRejected "replay as pass" (inspect {p with
      answer := .closure rows
      distinct := rows.length
      observed := {p.observed with exit := 0, origin := none}})
    let tr := traceOf p rows
    let some ss := sourceRows p.program rows | throw "missing source trace"
    unless SourceSem.agreeAt p.graph p.id.model ss &&
        SourceSem.engineNames p.graph p.id.model ss (.predicateFalse 0) do
      throw "reported invariant lacks diagnosis agreement"
    if replayB a.ir 1 rows then throw "IR accepted wrong occurrence"
    if Pipeline.Witness.replayNamedInvC a.translation.model.M tr 1 then
      throw "production translation accepted wrong slot"
    if Finite.accepts a.core (.failure (.invariant 0 1 "State" "no_lost_update") tr) then
      throw "F0029 accepted wrong slot"
    if SourceSem.checkReplay p.graph p.id.model ss (.predicateFalse 1) then
      throw "source accepted wrong slot"
    if SourceSem.engineNames p.graph p.id.model ss (.predicateFalse 1) then
      throw "engine order named wrong slot"
    if SourceSem.checkReplay p.graph p.id.model ss .stepFault ||
        SourceSem.checkReplay p.graph p.id.model ss (.predicateFault 0) then
      throw "source accepted a fault in place of the reported false invariant"
    checkB2Receipt p.graph p.call a.binding i slot ss
  | _, _, _ => throw s!"unexpected positive result for {role}"
  let some first := p.requests.head? | throw "missing request in positive control"
  expectRejected "missing type checks" (inspect {p with
    observed := {p.observed with mandatory := ["initialization"]}})
  expectRejected "shifted occurrence" (inspect {p with requests := [{first with occurrence := 1}]})
  expectRejected "shifted position" (inspect {p with requests := [{first with position := 1}]})
  expectRejected "shifted declaration span" (inspect {p with requests := [{first with lo := first.lo + 1}]})
  expectRejected "dropped request" (inspect {p with requests := []})
  return count

def checkEnvelope (raw : Json) : Except String Unit := do
  for (field,substitute) in [("mandatory",toJson ["initialization"]),
      ("exit",toJson (15 : Nat)),("options",toJson [("experimental-certify","")]),
      ("cached",.bool true)] do
    if let .ok _ := decode (raw.setObjVal! field substitute) then throw s!"accepted changed {field}"
  if (← raw.getObjValAs? String "kind") == "invariant" then
    if let .ok _ := decode (raw.setObjVal! "origin" .null) then throw "accepted missing origin"

/-- Typecheck the probes in the module gate. Only the controls gate
    executes them, once both B3 captures have been staged. -/
def run : Lean.Elab.Command.CommandElabM Unit := do
  for role in ["one_proc", "two_procs"] do
    let bytes ← IO.FS.readFile (System.FilePath.mk role / "rust-run.json")
    let outcome : Except String Nat := do
      let raw ← Json.parse bytes
      let p ← decode raw
      checkEnvelope raw
      exercise role p
    match outcome with
    | .ok count =>
      logInfo m!"checked {role} and corruption controls"
      if count > 0 then logInfo m!"rejected {count} source receipt mutations"
    | .error why => throwError "{role}: {why}"

end F0029.RustSearch.Controls

import SpecializationDiscoveryGate

/-! Controls use separate parser exports. Expected counts and diagnostics
are checked after the production pass and never supplied to discovery. -/
namespace Independence.Discovery.Challenge
open Surface Check General

def graph (label : String) : IO Graph := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"../{label}.json"))
  IO.ofExcept (decodeGraph json)

private def atToken (g : Graph) (d : Diag) (token msg : String) : IO Unit := do
  let text ← IO.FS.readFile g.entry
  let [left,_] := text.splitOn token | throw (IO.userError s!"ambiguous {token}")
  let lo := left.utf8ByteSize
  unless d.file == some g.entry && d.span.lo == lo && d.span.hi == lo + token.utf8ByteSize &&
      d.msg == msg do throw (IO.userError s!"{g.entry}: expected {msg} at {lo}, got {repr d}")

private def exhaustBelow (g : Graph) (need : Nat) : IO Unit := do
  for budget in List.range need do
    let .ok (.exhausted .first) := assess g "Audit" budget
      | throw (IO.userError s!"{g.entry}: first drain should exhaust at {budget}")

def accepted (g : Graph) (budget : Nat) : IO (Inventory × Execution) := do
  let .ok (.accepted i r) := assess g "Audit" budget
    | throw (IO.userError s!"{g.entry}: not accepted at {budget}")
  unless i.hits.length == 4 && i.requests.length == 7 && r.recording.monoTypes.length == 3 &&
      r.callersDone.pending.length == 5 && r.first.polls.length == 6 &&
      r.second.polls.length == 1 do throw (IO.userError "unexpected accepted work")
  return (i,r)

private def valid (label : String) : IO Unit := do
  let g ← graph label
  exhaustBelow g 6
  let (i,r) ← accepted g 6
  let (full,_) ← accepted g checkDepth
  unless i.records == full.records && i.edges == full.edges do
    throw (IO.userError s!"{label}: budget changed occurrences")
  -- Both drains receive the same budget. Isolate the second empty poll
  -- at its actual post-lowering state to test zero independently.
  unless (meter 0 [] ([],false) r.lowered).isNone do
    throw (IO.userError "empty second drain completed at zero")
  let some (.ok d) := meter 1 [] ([],false) r.lowered
    | throw (IO.userError "empty second drain exhausted at one")
  let [none] := d.polls | throw (IO.userError "missing final empty poll")
  IO.println s!"{label}: 4 sites, 7 visits, 3 allocations, 5 jobs, polls 6/1, exhausted 0..5"

private def invalid (label : String) (caller queued : Bool) (jobs : Nat) : IO Unit := do
  let g ← graph label
  let some src := meteredSource g "Audit" | throw (IO.userError "missing production start")
  let .ok (errors,s) := before.run src.start | throw (IO.userError "caller phase failed")
  let badCaller := "expected `Bool`, found `Int`"
  let badMethod := "expected `Int`, found `Bool`"
  if caller then
    let [d] := errors | throw (IO.userError s!"{label}: missing caller error")
    atToken g d "314" badCaller
  else unless errors.isEmpty do throw (IO.userError s!"{label}: unexpected caller error")
  unless queued do
    let .ok predicted := discover g "Audit" | throw (IO.userError "lost syntactic sites")
    unless predicted.hits.length == 4 && predicted.first == 6 &&
        (paths s).map Prod.snd == ["Offset<Nat>::choose_value"] &&
        s.monoTypes.map Prod.fst == [("Offset",[.nat])] do
      throw (IO.userError s!"{label}: rollback must retain only the uncalled sibling")
  unless s.pending.length == jobs do throw (IO.userError s!"{label}: wrong committed work")
  let some (.ok log) := meter (jobs+1) [] ([],false) s | throw (IO.userError "failed to drain")
  if queued then
    let [d] := log.errors | throw (IO.userError "missing queued failure")
    atToken g d "false" badMethod
  else unless log.errors.isEmpty do throw (IO.userError "unexpected queued failure")
  exhaustBelow g (jobs+1)
  let (token,msg) := if queued then ("false",badMethod) else ("314",badCaller)
  let .error actual := checkModelInfo g "Audit" true false
    | throw (IO.userError "invalid source passed production")
  atToken g actual token msg
  for n in [jobs+1,checkDepth] do
    let .ok (.rejected d) := assess g "Audit" n
      | throw (IO.userError s!"{label}: lost production diagnostic at {n}")
    atToken g d token msg
  IO.println s!"{label}: {jobs} jobs, exhausted 0..{jobs}, rejected at {jobs+1} and default: {msg}"

def budgets : IO Unit := do
  for label in ["original","reordered"] do valid label
  for label in ["before","between"] do invalid label true false 2
  invalid "queued" false true 5
  invalid "precedence" true true 3

end Independence.Discovery.Challenge

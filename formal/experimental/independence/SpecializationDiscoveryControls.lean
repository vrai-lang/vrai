import SpecializationDiscoveryMatrix

/-! Parser exports only. Check the production diagnostic, the rollback boundary and the last poll independently of the syntactic work estimate. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Lean (Json)

private def fixture (label : String) : IO Graph := do
  let row ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"pending/{label}.json"))
  IO.ofExcept (decodeGraph row)

private def short (g : Graph) (n : Nat) : IO Unit := do
  let .ok (.exhausted .first) := assess g "m" n
    | throw (IO.userError s!"{g.entry}: expected first-drain exhaustion at {n}")

private def atToken (g : Graph) (d : Diag) (token msg : String) : IO Unit := do
  let text ← IO.FS.readFile g.entry
  let [left,_] := text.splitOn token | throw (IO.userError s!"ambiguous {token}")
  let start := left.utf8ByteSize
  unless d.file == some g.entry && d.msg == msg && d.span.lo == start &&
      d.span.hi == start + token.utf8ByteSize do
    throw (IO.userError s!"{g.entry}: expected {msg} at {start}, got {repr d}")

private def rejectAt (g : Graph) (n : Nat) (token msg : String) : IO Unit := do
  let .ok (.rejected d) := assess g "m" n
    | throw (IO.userError s!"{g.entry}: expected rejection at {n}")
  atToken g d token msg
  let .error actual := checkModelInfo g "m" true false
    | throw (IO.userError "unmetered checker unexpectedly accepted")
  atToken g actual token msg
  short g (n-1)

private def pendingState (g : Graph) : IO (List Diag × St) := do
  let some src := read g "m" | throw (IO.userError s!"{g.entry}: reader failed")
  let .ok state := before.run src.start | throw (IO.userError s!"{g.entry}: declaration failed")
  return state

private def callerMessage := "expected `Bool`, found `Int`"
private def methodMessage := "expected `Int`, found `Bool`"

def rollbackControls : IO Unit := do
  for label in ["before","between"] do
    let g ← fixture label
    let .ok i := discover g "m" | throw (IO.userError s!"{label}: expected syntactic inventory")
    unless i.hits.length == 2 && i.work.count == 2 && i.first == 3 do
      throw (IO.userError s!"{label}: expected two syntactic specializations")
    let ([d],s) ← pendingState g | throw (IO.userError s!"{label}: missing caller diagnostic")
    atToken g d "5" callerMessage
    unless s.pending.isEmpty && s.monoTypes.isEmpty && s.monoDone.isEmpty && (paths s).isEmpty do
      throw (IO.userError s!"{label}: failed caller left committed work")
    rejectAt g 1 "5" callerMessage
    IO.println s!"{label}: two syntactic sites, rollback to zero jobs, rejection at one poll"

  -- A subsequent ordinary body is still checked after collect catches the
  -- invalid initializer. Its two queued methods must run before firstError.
  let row ← IO.ofExcept (Json.parse (← IO.FS.readFile "qualified/invalid.json"))
  let g ← IO.ofExcept (decodeGraph row)
  let (es,s) ← pendingState g
  unless es.length == 1 && s.monoTypes.length == 1 && s.pending.length == 2 &&
      (paths s).length == 1 do
    throw (IO.userError "failed initializer must leave only the later sibling's work")
  rejectAt g 3 "5" callerMessage
  IO.println "later sibling retained after rollback, rejection at three polls, exhaustion at two"

def queueControls : IO Unit := do
  for label in ["queued","precedence"] do
    let g ← fixture label
    let (es,s) ← pendingState g
    if label == "precedence" then
      let [later] := es | throw (IO.userError "missing competing caller diagnostic")
      atToken g later "6" callerMessage
    else unless es.isEmpty do throw (IO.userError "unexpected caller diagnostic")
    unless s.pending.length == 1 do throw (IO.userError s!"{label}: wrong queue size")
    let some (.ok log) := meter 2 [] ([],false) s | throw (IO.userError "drain failed")
    let [d] := log.errors | throw (IO.userError "missing pending diagnostic")
    atToken g d "true" methodMessage
    rejectAt g 2 "true" methodMessage
    IO.println s!"{label}: queued error wins at two polls, exhaustion at one"

def successControls : IO Unit := do
  let g ← fixture "repeated"
  let .ok (.accepted i r) := assess g "m" 2 | throw (IO.userError "repeated calls failed")
  unless i.defs.length == 2 && i.hits.length == 2 && i.requests.length == 4 &&
      r.recording.monoTypes.length == 1 && r.callersDone.pending.length == 1 &&
      r.first.polls.length == 2 && r.second.polls.length == 1 do
    throw (IO.userError "repeated calls must share one allocation and one method")
  short g 1
  let g ← fixture "unused"
  let .ok (.accepted i r) := assess g "m" 1 | throw (IO.userError "unused declarations failed")
  unless i.defs.length == 2 && i.hits.isEmpty && r.recording.monoTypes.isEmpty &&
      r.first.polls.length == 1 && r.second.polls.length == 1 do
    throw (IO.userError "unused declarations must leave both queues empty")
  unless (meter 0 [] ([],false) r.lowered).isNone do
    throw (IO.userError "second drain incorrectly completed without its empty poll")
  short g 0
  IO.println "repeated calls share one job, two unused declarations cost one poll per drain"

end Independence.Discovery

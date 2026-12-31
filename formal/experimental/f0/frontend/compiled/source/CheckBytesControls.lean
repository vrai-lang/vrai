import CheckBytes
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``fullClaim, ``replay_sound, ``checkWith_sound, ``checkTyped_sound,
      ``no_opposite, ``checked_proposal, ``checkBytes_sound,
      ``checkTyped, ``checkBytes, ``encodeProposal, ``decodeEvidence] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

-- Controls alone perform IO and graph JSON decoding. The proof sees only g.
def fixture (file model : String) : IO (RequestBytes × Surface.Graph) := do
  let graph ← IO.FS.readBinFile (file ++ ".json")
  let some json := String.fromUTF8? graph | throw (IO.userError "invalid graph UTF-8")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let bytes ← IO.FS.readBinFile file
  let sha ← IO.FS.readFile (file ++ ".sha")
  let rid ← IO.FS.readFile (file ++ "." ++ model ++ ".id")
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return (⟨1, rid, file, [⟨file, bytes, sha⟩], graph, model, .plain, ⟨16, 15, 4096, 30000⟩⟩, g)

def state (n : Int) : V := .con 0 [.int n]
def required : List Duty := [.step, .invariant 0, .deadlock]
def single : Tree := .node .leaf (state 0) .leaf
def cover : Evidence := .tree (.node single (state 1) .leaf)
def witness : Evidence := .trail [state 2, state 0] (.predicateFalse 0)

def proposal (r : RequestBytes) (e : Evidence) : Proposal :=
  ⟨r.requestId, r.model, required, e⟩

def isExpected (r : RequestBytes) (wantSafe : Bool) (d : Decision) : Bool :=
  match d with
  | .refused _ => false
  | .accepted o =>
    o.schemaVersion == 1 && o.requestId == r.requestId && o.model == r.model &&
    decide (o.duties = required) &&
    match o.scope, o.verdict with
    | .full, .safe n => wantSafe && n == 2 && d.exit == 0
    | .full, .violation (.invariant 0) (.predicateFalse 0) tr =>
      !wantSafe && decide (tr = [state 0, state 2]) && d.exit == 1
    | _, _ => false

def describe : Decision → String
  | .accepted o => match o.verdict with
    | .safe n => s!"safe {n}"
    | .violation _ _ tr => s!"violation of length {tr.length}"
  | .refused (.invalid msg) => "invalid " ++ msg
  | .refused (.unsupported msg) => "unsupported " ++ msg
  | .refused (.exhausted msg) => "exhausted " ++ msg

def expectResult (label : String) (r : RequestBytes) (wantSafe : Bool) (d : Decision) : IO Unit := do
  unless isExpected r wantSafe d do
    throw (IO.userError s!"FAIL {label} got {describe d} exit {d.exit}")
  let detail := if wantSafe then "safe states=2" else "violation trace=0,2 false slot=0"
  IO.println s!"PASS {label} {detail} full duties=step,invariant(0),deadlock exit={d.exit}"

def expectRefusal (label expected : String) (d : Decision) : IO Unit := do
  unless d.exit == 15 && describe d == expected do
    throw (IO.userError s!"FAIL {label} expected {expected} got {describe d} exit {d.exit}")
  IO.println s!"PASS {label} {describe d} exit={d.exit}"

def run : IO Unit := do
  let (good, g) ← fixture "sets.spock" "empty_set_ok"
  let (bad, b) ← fixture "sets.spock" "empty_set_bad"
  let (limited, c) ← fixture "limited.spock" "empty_set_ok"
  let t := proposal good cover
  let w := proposal bad witness
  let tb := encodeProposal t
  let wb := encodeProposal w
  expectResult "typed empty_set_ok" good true (checkTyped good g t)
  expectResult "typed empty_set_bad" bad false (checkTyped bad b w)
  expectResult "bytes empty_set_ok" good true (checkBytes good g tb)
  expectResult "bytes empty_set_bad" bad false (checkBytes bad b wb)
  let stub := Decision.refused (.unsupported "always")
  if isExpected good true stub || isExpected bad false stub then
    throw (IO.userError "FAIL constant refusal satisfied a verdict control")
  IO.println "PASS constant refusal fails both verdict expectations"
  expectRefusal "removed successor 1" "invalid unclean tree"
    (checkBytes good g (encodeEvidence (.tree single)))
  expectRefusal "wrong predicate" "invalid failure slot"
    (checkBytes bad b (encodeEvidence (.trail [state 2, state 0] (.predicateFalse 1))))
  expectRefusal "wrong diagnosis at real slot" "invalid failure or edge"
    (checkBytes bad b (encodeEvidence (.trail [state 2, state 0] (.predicateFault 0))))
  expectRefusal "inverted trail" "invalid trail start"
    (checkBytes bad b (encodeEvidence (.trail [state 0, state 2] (.predicateFalse 0))))
  expectRefusal "added constraint" "unsupported scope, filters or pending duties"
    (checkBytes limited c tb)
  expectRefusal "typed wrong model" "invalid model" (checkTyped good g { t with model := bad.model })
  expectRefusal "typed missing duties" "invalid duties" (checkTyped good g { t with duties := [] })
  expectRefusal "stale request" "invalid request" (checkTyped bad b { w with requestId := good.requestId })
  expectRefusal "borrowed tree" "invalid unclean tree" (checkBytes bad b tb)
  expectRefusal "borrowed trail" "invalid failure or edge" (checkBytes good g wb)
  expectRefusal "truncated" "invalid proposal encoding" (checkBytes bad b (wb.extract 0 (wb.size - 1)))
  expectRefusal "suffix" "invalid proposal encoding" (checkBytes good g (tb.push 0))
  expectRefusal "bad tag" "invalid proposal encoding" (checkBytes good g (ByteArray.empty.push 9))
  expectRefusal "version" "unsupported version" (checkBytes { good with schemaVersion := 2 } g tb)
  expectRefusal "byte cap" "exhausted proposal bytes"
    (checkBytes { good with limits := { good.limits with budget := 1 } } g tb)
  expectRefusal "state cap" "exhausted states"
    (checkBytes { good with limits := { good.limits with maxStates := 1 } } g tb)
  expectRefusal "edge cap" "exhausted trail"
    (checkBytes { bad with limits := { bad.limits with maxSteps := 0 } } b wb)

end F0.V11.Compiled.Controls

def main : IO Unit := F0.V11.Compiled.Controls.run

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
      ``checkTyped, ``checkBytes, ``encodeProposal, ``decodeEvidence, ``Wire.checkLimits] do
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

def encoded : Except Reason ByteArray → IO ByteArray
  | .ok bytes => pure bytes
  | .error why => throw (IO.userError s!"FAIL encoding {describe (.refused why)}")

def viaBytes (r : RequestBytes) (g : Surface.Graph) (e : Evidence) : IO Decision := do
  return checkBytes r g (← encoded (encodeEvidence e))

def terminalFailure (model : String) (expected : List Duty) (duty : Duty)
    (failure : SourceSem.Failure) : IO Unit := do
  let (r, g) ← fixture "terminal.spock" model
  let path := [state 0, state 1, state 2]
  let result ← viaBytes r g (.trail path.reverse failure)
  let .accepted o := result | throw (IO.userError s!"FAIL {model} got {describe result}")
  let .violation d f tr := o.verdict | throw (IO.userError s!"FAIL {model} safe")
  unless result.exit == 1 && decide (o.duties = expected) && decide (d = duty) &&
      decide (f = failure) && decide (tr = path) do
    throw (IO.userError s!"FAIL {model} duties, diagnosis or trace")
  IO.println s!"PASS {model} exact duties and failure trace=0,1,2 exit=1"

def semanticCases : IO Unit := do
  terminalFailure "ranged_faults" [.step, .range, .terminal 1, .deadlock]
    (.terminal 1) (.predicateFault 1)
  terminalFailure "step_faults" [.step, .terminal 0, .deadlock] .step .stepFault
  terminalFailure "stuck" [.step, .deadlock] .deadlock .deadlock
  let (r, g) ← fixture "terminal.spock" "bad_on_the_way"
  expectRefusal "earlier failure at 1" "invalid failure or edge"
    (← viaBytes r g (.trail [state 2, state 1, state 0] (.predicateFalse 0)))
  let (r, g) ← fixture "stops.spock" "within_limit_ok"
  let result ← viaBytes r g cover
  let .accepted o := result | throw (IO.userError s!"FAIL deadlock=false {describe result}")
  let .safe 2 := o.verdict | throw (IO.userError "FAIL deadlock=false verdict")
  unless result.exit == 0 && decide (o.duties = [.step, .invariant 0]) do
    throw (IO.userError "FAIL deadlock=false duties")
  IO.println "PASS deadlock=false safe states=2 duties=step,invariant(0) exit=0"

def numberCases (r : RequestBytes) (g : Surface.Graph) : IO Unit := do
  let tag ← encoded (Wire.putNat ByteArray.empty (ratTag 0 1))
  unless tag.size == 28 && (Wire.number 19 ⟨tag, 0⟩).isNone do
    throw (IO.userError "FAIL old width should reject the tag of 0/1")
  IO.println "PASS old 19-digit decoder rejects 28-digit Rational zero tag"
  let tooBig : Nat := 2 ^ (7 * Wire.maxDigits)
  let values : List V := [ratValue 0 1, ratValue (2^63 - 1) 1, ratValue (-(2^63)) 1,
    ratValue 1 (2^63 - 1), Ieee.toV .f64 0xffefffffffffffff, V.ofString "aλ🌊",
    .int (2^64 - 1), .int (.ofNat (tooBig - 1)), .int (.negSucc (tooBig - 1))]
  let bytes ← encoded (encodeEvidence (.trail values .stepFault))
  let some (.trail actual .stepFault) := decodeEvidence bytes
    | throw (IO.userError "FAIL wide fields decoding")
  unless decide (actual = values) do throw (IO.userError "FAIL changed wide fields")
  IO.println s!"PASS Rational, f64, Unicode, u64 and both {Wire.maxDigits}-digit extrema round-trip"
  let .error (.unsupported "integer width") := Wire.putNat ByteArray.empty tooBig
    | throw (IO.userError "FAIL oversized encoder field")
  IO.println "PASS over-width encoder refused"
  let wide ← encoded (Wire.putDigits (Wire.maxDigits + 1) ⟨#[1, 0, 1, 2]⟩ tooBig)
  expectRefusal "over-width integer" "invalid proposal encoding" (checkBytes r g wide)
  expectRefusal "noncanonical zero" "invalid proposal encoding"
    (checkBytes r g ⟨#[1, 0, 1, 2, 0x80, 0x00]⟩)

def skew (n : Nat) : Tree :=
  (List.range n).foldl (fun t _ => Tree.node t (.bool false) .leaf) Tree.leaf

def limitCases (r : RequestBytes) (g : Surface.Graph) : IO Unit := do
  -- No payload follows the offending header. Late checking would report
  -- invalid encoding instead of exhausting the budget.
  let one := { r with limits := { r.limits with maxStates := 1 } }
  expectRefusal "left child before payload" "exhausted states" (checkBytes one g ⟨#[0, 1, 1]⟩)
  expectRefusal "right child before payload" "exhausted states" (checkBytes one g ⟨#[0, 1, 0, 0, 1]⟩)
  expectRefusal "trail states before payload" "exhausted trail" (checkBytes one g ⟨#[1, 0, 2]⟩)
  expectRefusal "trail edges before payload" "exhausted trail"
    (checkBytes { r with limits := { r.limits with maxSteps := 0 } } g ⟨#[1, 0, 2]⟩)
  let edge ← encoded (encodeEvidence (.tree (skew 127)))
  let some (.tree t) := decodeEvidence edge | throw (IO.userError "FAIL depth 128")
  unless t.count == 127 do throw (IO.userError "FAIL skew truncated")
  IO.println "PASS tree depth 128 including leaf round-trip"
  let .error (.exhausted "tree depth") := encodeEvidence (.tree (skew 12000))
    | throw (IO.userError "FAIL deep tree encoding")
  IO.println "PASS encoder 12000 nodes on one side exhausted tree depth"
  -- A complete tree with 128 nodes on the left spine, then the leaf.
  let deep ← encoded (Wire.putTree 129 (ByteArray.empty.push 0) (skew 128))
  expectRefusal "tree depth 129" "exhausted tree depth"
    (checkBytes { r with limits := { r.limits with maxStates := 128 } } g deep)
  let nested := (List.range 128).foldl (fun v _ => V.list [v]) (V.bool false)
  let .error (.exhausted "value depth") := encodeEvidence (.trail [nested] .stepFault)
    | throw (IO.userError "FAIL deep value encoding")
  IO.println "PASS encoder value depth 129 exhausted value depth"
  let nestedBytes ← encoded (Wire.putValue 129 ⟨#[1, 0, 1]⟩ nested)
  expectRefusal "value depth 129" "invalid proposal encoding" (checkBytes r g nestedBytes)

def run : IO Unit := do
  let (good, g) ← fixture "sets.spock" "empty_set_ok"
  let (bad, b) ← fixture "sets.spock" "empty_set_bad"
  let (limited, c) ← fixture "limited.spock" "empty_set_ok"
  let t := proposal good cover
  let w := proposal bad witness
  let tb ← encoded (encodeProposal t)
  let wb ← encoded (encodeProposal w)
  expectResult "typed empty_set_ok" good true (checkTyped good g t)
  expectResult "typed empty_set_bad" bad false (checkTyped bad b w)
  expectResult "bytes empty_set_ok" good true (checkBytes good g tb)
  expectResult "bytes empty_set_bad" bad false (checkBytes bad b wb)
  let stub := Decision.refused (.unsupported "always")
  if isExpected good true stub || isExpected bad false stub then
    throw (IO.userError "FAIL constant refusal satisfied a verdict control")
  IO.println "PASS constant refusal fails both verdict expectations"
  expectRefusal "removed successor 1" "invalid unclean tree"
    (← viaBytes good g (.tree single))
  expectRefusal "wrong predicate" "invalid failure slot"
    (← viaBytes bad b (.trail [state 2, state 0] (.predicateFalse 1)))
  expectRefusal "wrong diagnosis at real slot" "invalid failure or edge"
    (← viaBytes bad b (.trail [state 2, state 0] (.predicateFault 0)))
  expectRefusal "inverted trail" "invalid trail start"
    (← viaBytes bad b (.trail [state 0, state 2] (.predicateFalse 0)))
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
  expectRefusal "wrong entry" "invalid graph identity" (checkBytes { good with entry := "" } g tb)
  expectRefusal "empty tree" "invalid initial coverage" (← viaBytes good g (.tree .leaf))
  semanticCases
  numberCases good g
  limitCases good g

end F0.V11.Compiled.Controls

def main : IO Unit := F0.V11.Compiled.Controls.run

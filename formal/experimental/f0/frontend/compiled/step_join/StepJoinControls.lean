import StepJoin
import ReachControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.StepJoin.Controls

open ReachChecks (fixture values)
open SourceDraft (Setting)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``StepEvidence, ``StepError, ``StepDecision, ``successorRows, ``edgeError,
      ``replayStep, ``replayStep_sound, ``stepScope, ``stepScope_sound, ``evidenceSize, ``checkStep,
      ``checkStep_sound, ``checkStep_exclusive, ``StepRequest, ``StepProposal, ``StepBindError,
      ``StepReply, ``StepRequest.matchesGraph, ``StepEvidence.edges, ``checkStepBind,
      ``StepEvidence.Records, ``StepBinding, ``checkStepBind_sound, ``checkStepBind_exclusive, ``checkStepBytes] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def load (file model : String) : IO (RequestBytes × Surface.Graph) := do
  let g ← fixture file
  let graph ← IO.FS.readBinFile (file ++ ".json")
  let bytes ← IO.FS.readBinFile file
  let sha := (← IO.FS.readFile (file ++ ".sha")).trimAscii.toString
  let id := (← IO.FS.readFile (model ++ ".id")).trimAscii.toString
  return (⟨4, id, file, [⟨file, bytes, sha⟩], graph, model, .plain, ⟨10000,10000,67108864,30000⟩⟩, g)

def get {α} (m : String) (x : Except StepJoin.Error α) : IO α := do
  match x with
  | .ok a => return a
  | .error why => throw (.userError s!"{m}: {repr why}")

def checkpoint : IO Unit := do
  for (file, model, count) in [("sequence_window.spock","wrap_safe",3),
      ("pilot.spock","step",2), ("pilot.spock","skip",0)] do
    let (r,g) ← load file model
    let b ← get model (produce r g)
    let x ← get model (checkStepBytes r g b)
    let .Full := x.reply.scope | throw (.userError "expected full")
    match x.reply.evidence with
    | .tree t rows =>
      unless count != 0 && t.count == count && rows.length == count do
        throw (.userError "wrong cover")
      IO.println s!"PASS {model} safe states={count} bytes={b.size}"
    | .edge tr slot =>
      unless count = 0 ∧ slot = 0 ∧ tr = values [2,0] do throw (.userError "wrong edge")
      IO.println s!"PASS {model} edge 0->2 slot=0 bytes={b.size}"
    | _ => throw (.userError "wrong evidence")
  IO.println "CHECKPOINT 43 step.change"

def refused (label : String) (g : Surface.Graph) (r : RequestBytes) (bytes : ByteArray)
    (why : StepJoin.Error) : IO Unit := do
  let .error actual := checkStepBytes r g bytes | throw (.userError s!"accepted {label}")
  unless why = actual do throw (.userError s!"{label} expected {repr why}, got {repr actual}")
  IO.println s!"PASS {label} refused {repr why}"

def typed (label : String) (g : Surface.Graph) (r : StepRequest) (l : Listing) (e : StepEvidence)
    (why : StepBindError) : IO Unit := do
  let .error actual := checkStepBind r g ⟨r, l, [], e⟩ | throw (.userError s!"accepted {label}")
  unless why = actual do throw (.userError s!"{label} expected {repr why}, got {repr actual}")
  IO.println s!"PASS {label} refused {repr why}"

def packet (r : RequestBytes) (l : Listing) (e : StepEvidence)
    (omitted : List Setting := []) : IO ByteArray := do
  let h ← get r.model (Write.header r l omitted)
  get r.model (Write.payload (cap r) h e)

def limits : IO Unit := do
  let (r, g) ← load "pilot.spock" "step"
  let b ← get r.model (produce r g)
  let exact := { r with limits := ⟨2, 2, b.size, 1⟩ }
  let x ← get "exact" (checkStepBytes exact g b)
  let p := x.proposal
  let .tree t [out, back] := p.evidence | throw (.userError "cycle")
  unless back = values [0] do throw (.userError "missing return")
  refused "dropped return" g r (← packet r p.rules (.tree t [out, []])) (.bind (.replay .successors))
  refused "projected full" g r (← packet r p.rules p.evidence [("expect", 2)]) .scope
  refused "trailing" g r (b.push 0) .trailing
  refused "short" g r (b.extract 0 (b.size-1)) .format
  refused "bytes" g { exact with limits.budget := b.size-1 } b .bytes
  refused "states" g { exact with limits.maxStates := 1 } b .states
  refused "steps" g { exact with limits.maxSteps := 1 } b .steps
  refused "time" g { exact with limits.timeoutMs := 0 } b .timeout
  refused "v3" g { r with schemaVersion := 3 } b .version
  refused "other snapshot" g { r with requestId := String.ofList (List.replicate 64 '0') } b .request
  refused "same model other root" { g with root := g.root ++ "/other" } r b .graph
  let other := { g with root := g.root ++ "/other" }
  let crossed := { r with graphBytes := (Surface.encGraph other).compress.toUTF8 }
  refused "other graph even with reused id" other crossed b .request
  let h ← get "header" (Write.header r p.rules [])
  refused "noncanonical number" g r (((h.push 2).push 128).push 0) .format
  let enormous := (List.replicate 36 (255 : UInt8)).foldl ByteArray.push ((h.push 2).push 0)
  refused "oversize vector" g r (enormous.push 1) .states
  refused "overwide varint" g r ((enormous.push 128).push 1) .format
  refused "deep" g r ((List.replicate 128 (1 : UInt8)).foldl ByteArray.push (h.push 0)) .depth
  let rr := p.echo
  typed "empty id" g { rr with requestId := "" } p.rules p.evidence .graph
  typed "files" g { rr with files := r.entry :: rr.files } p.rules p.evidence .graph
  typed "failed lower" { g with lowered := [(r.model, some "failed")] } rr p.rules p.evidence .graph
  let huge := { rr with maxStates := 10001, maxSteps := 10001 }
  let xs := List.replicate 10001 (ReachChecks.state 0)
  typed "hard states" g huge p.rules (.state xs 0) (.replay .limit)
  typed "hard steps" g huge p.rules (.tree t [xs, []]) .steps
  let generous := { r with limits.maxStates := 10001, limits.maxSteps := 10001 }
  refused "raw steps cap" g generous (← packet r p.rules (.tree t [xs, []])) .steps
  refused "trace cap" g generous (← packet r p.rules (.state xs 0)) .states
  refused "extra empty rows" g r (← packet r p.rules (.tree t [out, back, []])) .states

def negatives : IO Unit := do
  let (r, g) ← load "back.spock" "back"
  let b ← get "back" (produce r g)
  let x ← get "back" (checkStepBytes r g b)
  let .edge tr 0 := x.reply.evidence | throw (.userError "return failure")
  unless tr = values [0,1,0] do throw (.userError "wrong return")
  IO.println "PASS back 0->1->0"
  let t := Tree.node .leaf (ReachChecks.state 0) (.node .leaf (ReachChecks.state 1) .leaf)
  let cover := StepEvidence.tree t [values [1], values [0]]
  refused "bad return as safe" g r (← packet r x.reply.rules cover) (.bind (.replay .unheld))
  let (o, h) ← load "back.spock" "omit"
  refused "projected safe" h o (← get "omit" (produce o h)) (.bind (.replay .projection))
  let (a, ag) ← load "back.spock" "extra"
  typed "extra omission" ag (StepJoin.request a) x.reply.rules (.edge tr 0) (.replay .projection)
  let (dup, dg) ← load "back.spock" "repeated"
  typed "repeated" { dg with lowered := [(dup.model, none)] } (StepJoin.request dup) ⟨2, ["up","up"]⟩ cover (.replay .program)
  let (s, f) ← load "step_props.spock" "ordered"
  let e := StepEvidence.edge (values [4,2,0]) 1
  let l : Listing := ⟨3, ["rises", "not_from_two", "never_four"]⟩
  let _ ← get "ordered" (checkStepBytes s f (← packet s l e))
  refused "swapped" f s (← packet s ⟨3, ["rises","never_four","not_from_two"]⟩ e) .rules
  refused "missing" f s (← packet s ⟨3, ["rises","not_from_two"]⟩ e) .rules
  refused "slot" f s (← packet s l (.edge (values [4,2,0]) 2)) (.bind (.replay .stepFailure))
  for (m, rule, path, reason) in ([
      ("bad_state", "never_four", [4,1,0], StepError.unsettled),
      ("faulting", "faults_from_three", [4,3,0], .stepFault),
      ("too_many", "many", [1,0], .stepGap)] : List (String × String × List Int × StepError)) do
    let (a, g) ← load "step_props.spock" m
    let b ← packet a ⟨3,[rule]⟩ (.edge (values path) 0)
    refused m g a b (.bind (.replay reason))


-- The controls only read frames from the Rust example. NativeMain keeps
-- ownership of the installed parser, transport and process supervision.
open Lean (Json)
private def header (n : Nat) : ByteArray :=
  ⟨#[ (n / 16777216).toUInt8, (n / 65536).toUInt8, (n / 256).toUInt8, n.toUInt8 ]⟩

private def readExact (stream : IO.FS.Stream) (size : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < size do
    let chunk ← stream.read (min 65536 (size - buf.size)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf
-- Require standard padded base64, including zero unused bits.
private def decodeBytes (s : String) : Except String ByteArray := do
  let mut bytes := ByteArray.empty
  let mut bits := 0
  let mut pending := 0
  let mut pad := 0
  for c in s.toUTF8 do
    let n := c.toNat
    if n == 61 then
      pad := pad + 1
      continue
    if pad != 0 then throw "interior base64 padding"
    let d := if 65 ≤ n && n ≤ 90 then n - 65
             else if 97 ≤ n && n ≤ 122 then n - 71
             else if 48 ≤ n && n ≤ 57 then n + 4
             else if n == 43 then 62 else if n == 47 then 63 else 64
    if d == 64 then throw "invalid base64 character"
    pending := pending * 64 + d
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      bytes := bytes.push (pending / 2 ^ bits).toUInt8
      pending := pending % (2 ^ bits)
  unless s.utf8ByteSize % 4 == 0 && pad ≤ 2 && bits == 2 * pad && pending == 0 do
    throw "invalid base64 padding"
  return bytes

private def envelope (j : Json) : Except String (RequestBytes × Surface.Graph) := do
  let raw ← j.getObjVal? "graph"
  let graph ← Surface.decodeGraph raw
  let inputs ← (← (← j.getObjVal? "files").getArr?).toList.mapM fun f => do
    let bytes ← decodeBytes (← f.getObjValAs? String "bytes_b64")
    return InputFile.mk (← f.getObjValAs? String "path") bytes (← f.getObjValAs? String "bytes_sha256")
  let l ← j.getObjVal? "limits"
  let limits : Limits := ⟨← l.getObjValAs? Nat "max_states", ← l.getObjValAs? Nat "max_steps",
    ← l.getObjValAs? Nat "budget", ← l.getObjValAs? Nat "timeout_ms"⟩
  return (⟨← j.getObjValAs? Nat "schema_version", ← j.getObjValAs? String "request_id",
    ← j.getObjValAs? String "entry", inputs, raw.compress.toUTF8,
    ← j.getObjValAs? String "model", .plain, limits⟩, graph)

private def run (r : RequestBytes) (g : Surface.Graph) :
    Except StepJoin.Error (UInt32 × ByteArray) := do
  let bytes ← produce r g
  render (← checkStepBytes r g bytes)

def driver : IO UInt32 := do
  let stream ← IO.getStdin
  let h ← readExact stream 4
  let n := h.data.foldl (fun k b => k * 256 + b.toNat) 0
  if h.size != 4 || n > 67108864 then return 15
  let body ← readExact stream n
  if body.size != n || !(← stream.read 1).isEmpty then return 15
  let some s := String.fromUTF8? body | return 15
  let (r, g) ← IO.ofExcept (Lean.Json.parse s >>= envelope)
  let (code, out) := match run r g with
    | .ok result => result
    | .error why => (15, (reprStr why).toUTF8)
  let stdout ← IO.getStdout
  stdout.write (header out.size)
  stdout.write out
  stdout.flush
  return code

end F0.V11.Compiled.StepJoin.Controls

open F0.V11.Compiled.StepJoin.Controls in
def main : List String → IO UInt32
  | ["checkpoint"] => do checkpoint; return 0
  | ["controls"] => do limits; negatives; return 0
  | [] => driver
  | _ => return 15

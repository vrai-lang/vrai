import Propose
import Surface.Json

namespace F0.V11.Compiled.ProposeControls

open SourceSem (Failure)

def state (n : Nat) : V := .con 0 [.int (.ofNat n)]
def duties : List Duty := [.step, .invariant 0, .deadlock]

def fixture (file model : String) : IO (RequestBytes × Surface.Graph) := do
  let graph ← IO.FS.readBinFile (file ++ ".json")
  let some json := String.fromUTF8? graph | throw (IO.userError "invalid graph UTF-8")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let bytes ← IO.FS.readBinFile file
  let sha ← IO.FS.readFile (file ++ ".sha")
  let rid ← IO.FS.readFile (file ++ "." ++ model ++ ".id")
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return (⟨1, rid, file, [⟨file, bytes, sha⟩], graph, model, .plain, ⟨1025, 1024, 65536, 30000⟩⟩, g)

def describe : Reason → String
  | .invalid msg => "invalid " ++ msg
  | .unsupported msg => "unsupported " ++ msg
  | .exhausted msg => "exhausted " ++ msg

def inorder : Tree → List V → List V
  | .leaf, tail => tail
  | .node l v r, tail => inorder l (v :: inorder r tail)

-- Count the leaf as a level because Wire.tree consumes fuel there too.
def levels : Tree → Nat
  | .leaf => 1
  | .node l _ r => 1 + max (levels l) (levels r)

@[noinline] def search (r : RequestBytes) (g : Surface.Graph) : IO ByteArray := do
  match propose r g with
  | .error why => throw (IO.userError s!"FAIL {r.model} proposer {describe why}")
  | .ok bytes => return bytes

@[noinline] def replayBytes (r : RequestBytes) (g : Surface.Graph) (bytes : ByteArray) : IO Reply := do
  match checkBytes r g bytes with
  | .refused why => throw (IO.userError s!"FAIL {r.model} replay bytes={bytes.size} {describe why}")
  | .accepted o => return o

-- Timings exclude the parser, fixture IO and independent control assertions.
def checked (r : RequestBytes) (g : Surface.Graph) (expected : List Duty := duties) :
    IO (Evidence × Reply) := do
  let start ← IO.monoNanosNow
  let bytes ← search r g
  let middle ← IO.monoNanosNow
  let o ← replayBytes r g bytes
  let stop ← IO.monoNanosNow
  IO.println s!"NATIVE {r.model} bytes={bytes.size} propose_ns={middle-start} check_ns={stop-middle} total_ns={stop-start}"
  unless o.schemaVersion == 1 && o.requestId == r.requestId && o.model == r.model &&
      decide (o.duties = expected) do
    throw (IO.userError s!"FAIL {r.model} reply binding or duties")
  let some e := decodeEvidence bytes | throw (IO.userError "FAIL decoder")
  return (e, o)

def closed (r : RequestBytes) (g : Surface.Graph) (count height : Nat) : IO Tree := do
  let (e, o) ← checked r g
  let .tree t := e | throw (IO.userError s!"FAIL {r.model} expected tree")
  let .safe n := o.verdict | throw (IO.userError s!"FAIL {r.model} expected safe")
  unless (Decision.accepted o).exit == 0 && n == count && levels t == height &&
      decide (inorder t [] = (List.range count).map state) do
    throw (IO.userError s!"FAIL {r.model} nodes={n} levels={levels t}")
  IO.println s!"PASS {r.model} full safe 0..{count-1} nodes={n} levels={levels t} exit=0"
  return t

def violated (r : RequestBytes) (g : Surface.Graph) (want : List V)
    (d : Duty) (f : Failure) (label : String) : IO (List V) := do
  let (e, o) ← checked r g
  let .trail rev diag := e | throw (IO.userError s!"FAIL {r.model} expected trail")
  let .violation duty failure tr := o.verdict | throw (IO.userError s!"FAIL {r.model} expected violation")
  unless (Decision.accepted o).exit == 1 && decide (duty = d) && decide (failure = f) &&
      decide (diag = f) && decide (tr = want) && decide (rev = want.reverse) do
    throw (IO.userError s!"FAIL {r.model} wrong path or failure, states={tr.length}")
  IO.println s!"PASS {r.model} full violation {label} states={tr.length} exit=1"
  return rev

def expectStop (label expected : String) (r : RequestBytes) (g : Surface.Graph) : IO Unit := do
  match propose r g with
  | .ok _ => throw (IO.userError s!"FAIL {label} unexpected proposal")
  | .error why =>
    unless describe why == expected && (Decision.refused why).exit == 15 do
      throw (IO.userError s!"FAIL {label} got {describe why}")
    IO.println s!"PASS {label} {describe why} exit=15"

def expectBroken (label expected : String) (r : RequestBytes) (g : Surface.Graph) (e : Evidence) :
    IO Unit := do
  let .ok bytes := encodeEvidence e | throw (IO.userError s!"FAIL {label} encoding")
  let d := checkBytes r g bytes
  let .refused why := d | throw (IO.userError s!"FAIL {label} accepted")
  unless describe why == expected && d.exit == 15 do
    throw (IO.userError s!"FAIL {label} got {describe why}")
  IO.println s!"PASS {label} checker {describe why} exit=15"

def rationalCases : IO Unit := do
  -- The unchanged language pair computes with Rational in predicates.
  let (ok, g) ← fixture "decimal.spock" "discounted_ok"
  let (bad, b) ← fixture "decimal.spock" "discounted_bad"
  let _ ← closed ok g 2 3
  let _ ← violated bad b [state 0, state 2] (.invariant 0) (.predicateFalse 0) "0->2 false slot=0"
  -- Here the evidence itself must carry two wide Rational map keys.
  let keys : V := .con 0 [.list [.con 0 [ratValue 2 5, .int 2], .con 0 [ratValue 1 2, .int 1]]]
  let (ordered, g) ← fixture "rationals.spock" "ordered"
  let (e, o) ← checked ordered g [.step, .invariant 0, .invariant 1, .deadlock]
  let .tree (.node .leaf v .leaf) := e | throw (IO.userError "FAIL ordered tree")
  let .safe 1 := o.verdict | throw (IO.userError "FAIL ordered verdict")
  unless decide (v = keys) do throw (IO.userError "FAIL ordered Rational keys")
  IO.println "PASS ordered safe one state with Rational keys 2/5,1/2"
  let (wrong, g) ← fixture "rationals.spock" "wrong_key"
  let _ ← violated wrong g [keys] (.invariant 0) (.predicateFalse 0) "Rational keys false slot=0"
  let (bucket, g) ← fixture "token_bucket_rational.spock" "bounded_bucket"
  let (e, o) ← checked bucket g [.step, .invariant 0]
  let .tree t := e | throw (IO.userError "FAIL bucket tree")
  let .safe 156 := o.verdict | throw (IO.userError "FAIL bucket verdict")
  unless t.count == 156 && t.has (.con 0 [ratValue 0 1, .int 0]) &&
      t.has (.con 0 [ratValue 5 3, .int 1]) do
    throw (IO.userError "FAIL bucket cover")
  IO.println "PASS bounded_bucket safe 156 states including 0/1 and 5/3"

def run : IO Unit := do
  rationalCases
  let (ok, g) ← fixture "sets.spock" "empty_set_ok"
  let (bad, b) ← fixture "sets.spock" "empty_set_bad"
  let t ← closed ok g 2 3
  let _ ← violated bad b [state 0, state 2] (.invariant 0) (.predicateFalse 0) "0->2 false slot=0"
  let (goodCounter, cg) ← fixture "counter.spock" "counter_ok"
  let (badCounter, cb) ← fixture "counter.spock" "counter_bad"
  let _ ← closed goodCounter cg 1025 12
  let rev ← violated badCounter cb ((List.range 1025).map state)
    (.invariant 0) (.predicateFalse 0) "0..1024 false slot=0"
  let (stuck, s) ← fixture "branch.spock" "stuck"
  let _ ← violated stuck s [state 0, state 2] .deadlock .deadlock "0->2 shortest deadlock"
  let (filtered, c) ← fixture "branch.spock" "filtered"
  expectStop "filtered" "unsupported scope, filters or pending duties" filtered c
  expectStop "wrong entry" "invalid graph identity" { ok with entry := "" } g
  -- Directly vary the typed limits. Request hashing belongs to transport.
  expectStop "state cap" "exhausted states"
    { goodCounter with limits := { goodCounter.limits with maxStates := 1024 } } cg
  expectStop "fanout cap" "exhausted states"
    { stuck with limits := { stuck.limits with maxStates := 2 } } s
  expectStop "trail cap" "exhausted trail"
    { badCounter with limits := { badCounter.limits with maxSteps := 1023 } } cb
  expectStop "byte cap" "exhausted proposal bytes"
    { ok with limits := { ok.limits with budget := 15 } } g
  -- Damage the actual proposals after search. Keep valid encodings, starts
  -- and diagnoses so only semantic replay can catch the missing successor/edge.
  let zero :: _ := inorder t [] | throw (IO.userError "FAIL empty cover")
  expectBroken "dropped successor 1" "invalid unclean tree" ok g (.tree (.node .leaf zero .leaf))
  let last :: _ :: rest := rev | throw (IO.userError "FAIL short counterexample")
  expectBroken "skipped penultimate state" "invalid failure or edge" badCounter cb
    (.trail (last :: rest) (.predicateFalse 0))

end F0.V11.Compiled.ProposeControls

def main : IO Unit := F0.V11.Compiled.ProposeControls.run

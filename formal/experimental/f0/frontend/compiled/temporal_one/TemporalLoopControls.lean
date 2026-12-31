import CheckTemporalLoop
import TemporalHoldControls

namespace F0.V11.Compiled.Temporal

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``loopTag, ``decodeLoop, ``loopFailure, ``checkTemporalLoop,
      ``checkTemporalLoop_sound, ``checkTemporal_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

namespace LoopControls
open Controls

def loadGraph (file : String) (paths : List String) : IO Surface.Graph := do
  let text ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse text >>= Surface.decodeGraph)
  unless g.entry == file ++ ".spock" && g.files.map (·.path) == paths do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def state (x : Int) : V := .con 0 [.int x]
def place : Occurrence := ⟨3, 0⟩

def pack (k : Occurrence) (vs : List V) (back : Nat) : Except String ByteArray := do
  let b ← nat (ByteArray.empty.push loopTag.toUInt8) k.position
  let b ← nat b k.index
  let b ← vector (putV maxDepth) b vs
  nat b back

def fixture (g : Surface.Graph) (m : String) : IO (TemporalContext × JudgedT × List V) := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering {m}")
  let .ok c := readT g m | throw (IO.userError s!"readT {m}")
  let [j] := c.judged | throw (IO.userError "expected one property")
  let .closed vs := Search.exploreR c.refined 64 | throw (IO.userError "exploration")
  return (c, j, vs)

def proposeLoop (g : Surface.Graph) : IO ByteArray := do
  let (c, j, vs) ← fixture g "arrives_bad"
  let .refuted l := Search.judge c vs (Search.waysOf c vs) j | throw (IO.userError "no counterexample")
  IO.ofExcept (pack j.at_ l.states l.stem.length)

def verify (g : Surface.Graph) (m name : String) (bytes : ByteArray) (expected : Loop V) : IO Unit := do
  match checkTemporalLoop g m bytes with
  | .error why => throw (IO.userError s!"FAIL {name} refused {why}")
  | .ok (k, l) =>
    unless decide (k = place ∧ l = expected) do throw (IO.userError s!"FAIL {name} wrong witness")
    IO.println s!"PASS {name} refuted({k.position},{k.index}) states={l.states.length} return={l.stem.length}"

def refuse (g : Surface.Graph) (m name : String) (bytes : ByteArray) (why : String) : IO Unit := do
  let .error got := checkTemporalLoop g m bytes | throw (IO.userError s!"FAIL {name} accepted")
  unless got == why do throw (IO.userError s!"FAIL {name} expected={why} observed={got}")
  IO.println s!"PASS {name} expected={why} refused={got}"

def trap (g : Surface.Graph) : IO Unit := do
  let (c, j, vs) ← fixture g "trapped"
  let .error (v, some stuck) := Search.waysOf c vs | throw (IO.userError "expected a trap proof")
  unless v.same (state 1) && stops c v stuck && mem v (legal.steps c.base (state 0)) &&
      mem (state 0) c.base.starts do throw (IO.userError "unconfirmed trap at 1")
  -- Supply the actual fair loop at the start, omitting only the trapped state.
  let ways : Map Way := .node .leaf (state 0) (.loop ⟨[], state 0, []⟩) .leaf
  let .holds p := Search.judge c vs (.ok ways) j | throw (IO.userError "missing empty product")
  let bytes ← IO.ofExcept (encode ⟨build vs, p⟩)
  let e ← roundTrip bytes
  let x := c.product j
  unless x.begins e.cert.nodes j.form.plain && decide (x.arcs e.cert.nodes = some e.cert.arcs) &&
      e.cert.empty.check x.conds e.cert.arcs do throw (IO.userError "invalid emptiness proof")
  expect g "trapped" "reachable trap with empty product" bytes (.error "continuations")

def run : IO Unit := do
  let start ← IO.monoMsNow
  let g ← loadGraph "linear" ["linear.spock"]
  let loaded ← IO.monoMsNow
  let bytes ← proposeLoop g
  let made ← IO.monoMsNow
  let (k, l) ← IO.ofExcept (decodeLoop bytes)
  let decoded ← IO.monoMsNow
  let aside : Loop V := ⟨[], state 0, [state 2]⟩
  unless decide (k = place ∧ l = aside) do throw (IO.userError "wrong decoded cycle")
  let again ← IO.ofExcept (pack k l.states l.stem.length)
  unless bytes.data == again.data do throw (IO.userError "loop round trip")
  IO.println s!"LOOP bytes={bytes.size} states=[0,2] return=0 occurrence=3/0"
  IO.println s!"ms graph={loaded - start} search_encode={made - loaded} decode={decoded - made}"
  let m := "arrives_bad"
  verify g m "arrives_bad" bytes aside
  let checked ← IO.monoMsNow
  let bad := fun (name : String) (xs : List Int) (back : Nat) (why : String) => do
    refuse g m name (← IO.ofExcept (pack place (xs.map state) back)) why
  bad "unfair stutter" [0] 0 "fairness"
  bad "past end" [0, 2] 2 "return index"
  bad "empty" [] 0 "empty loop"
  bad "wrong start" [2, 0] 0 "start"
  bad "illegal step" [0, 1] 0 "edge"
  refuse g m "wrong slot" (← IO.ofExcept (pack ⟨4, 0⟩ l.states 0)) "occurrence"
  refuse g m "wrong index" (← IO.ofExcept (pack ⟨3, 1⟩ l.states 0)) "occurrence"
  refuse g m "truncated" (bytes.extract 0 (bytes.size - 1)) "truncated"
  refuse g m "trailing" (bytes.push 0) "trailing"
  let big ← IO.ofExcept (nat (bytes.extract 0 3) (maxLength + 1))
  refuse g m "oversized states" big "length"
  refuse g m "oversized loop" (ByteArray.mk (Array.replicate (maxBytes + 1) 0)) "bytes"
  refuse g m "substituted tree tag" (ByteArray.mk (bytes.data.setIfInBounds 0 1)) "loop tag"
  refuse g m "hold as loop" (← propose g "arrives_ok") "loop tag"
  expect g "arrives_ok" "loop as hold" bytes (.error "tree tag")
  refuse g "arrives_ok" "same counterexample" bytes "edge"
  refuse g "arrives_ok" "satisfied property" (← IO.ofExcept (pack place [state 0, state 1] 0)) "property"
  let casesGraph ← loadGraph "cases" ["cases.spock", "target.spock"]
  let (c, _, _) ← fixture casesGraph "subcycle"
  let whole : Loop V := ⟨[], state 0, [state 1, state 0, state 2]⟩
  unless c.fairness.clauses.map (·.strong) == [false, true] &&
      c.fairness.clauses.map (c.fairness.kept aside) == [true, true] &&
      c.fairness.clauses.map (c.fairness.kept whole) == [true, false] do
    throw (IO.userError "weak/strong discrimination")
  verify casesGraph "subcycle" "strong kept" bytes aside
  let wholeBytes ← IO.ofExcept (pack place whole.states 0)
  refuse casesGraph "subcycle" "strong broken" wholeBytes "fairness"
  refuse casesGraph "subcycle" "illegal closing edge" (← IO.ofExcept (pack place whole.states 1)) "edge"
  verify casesGraph "subcycle" "repeated zero" (← IO.ofExcept (pack place whole.states 2))
    ⟨[state 0, state 1], state 0, [state 2]⟩
  let finish ← IO.ofExcept (pack place [state 0, state 1, state 3] 2)
  verify casesGraph "recurs" "terminal stutter" finish ⟨[state 0, state 1], state 3, []⟩
  refuse casesGraph "faulty" "predicate fault" finish "answers"
  refuse casesGraph "faulty_fairness" "fairness fault" finish "answers"
  trap casesGraph
  IO.println s!"ms check={checked - decoded} remaining={(← IO.monoMsNow) - checked}"

end LoopControls
end F0.V11.Compiled.Temporal

#eval F0.V11.Compiled.Temporal.LoopControls.run

import TraceWire

/-! Runtime controls only. No graph, observation or search result is quoted. -/

namespace F0.V11.TraceWire.Controls
open TraceChanges
open Lean (Json)

open Lean in
run_cmd do
  for root in [``TraceWire.parseBytes, ``TraceWire.graphOf, ``TraceWire.run,
      ``joined_input, ``found_agrees, ``noMatch_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"WIRE AXIOMS {root} {axs.toList}"

def requireOk {α : Type} (label : String) : Except String α → IO α
  | .ok x => pure x
  | .error why => throw (IO.userError s!"{label}: {why}")

def toggle (z : Int) : V := .con 0 [.con 0 [.int 3, .int z]]
def toggled := [toggle 0, toggle 1]
def frame (stamp x z : Int) : V := .con 0 [.int stamp, .con 0 [.int x, .int 6, .int z]]
def start := frame 0 5 7
def left := frame 1 8 7
def right := frame 1 5 9

def describe : Reply → String
  | .malformedGraph why => s!"malformed graph {why}"
  | .malformedTrace why => s!"malformed trace {why}"
  | .joined (.unsupported why) => s!"unsupported {repr why}"
  | .joined (.searched .noMatch) => "noMatch"
  | .joined (.searched .inconclusive) => "inconclusive"
  | .joined (.searched (.found states)) =>
    if states = toggled then "found (3,0) → (3,1)"
    else if states = [start, left] then "found start → left"
    else if states = [start, right] then "found start → right"
    else "found unexpected path"

def expect (label : String) (actual expected : Reply) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {describe expected}, got {describe actual}")
  IO.println s!"PASS {label} {describe actual}"

def modelName := "component_ok"
def entry := "ci/language_pairs/first/component.spock"

-- Check the ordinary report independently, including the proposed successor
-- in the miss. The shell also checks the CLI exit status.
def ordinary (name : String) (report : Json) (diff : Option Difference) : Except String Unit := do
  let get := report.getObjVal?
  unless (← get "model") == .str modelName && (← get "spec") == .str entry &&
      (← get "trace") == .str s!"ci/language_pairs/first/{name}.trace" do
    throw "ordinary request changed"
  let initial ← Json.parse r#"{"action":null,"args":[],"state":{"n":[3,0]}}"#
  let step ← Json.parse r#"{"action":"State::toggle","args":[],"state":{"n":[3,1]}}"#
  let atLine := fun (line : Nat) (j : Json) => j.setObjVal! "line" (Surface.jnat line)
  let behavior ← (← get "behavior").getArr?
  unless behavior[0]? == some (atLine 1 initial) do throw "ordinary line 1 changed"
  let outcome ← get "outcome"
  match diff with
  | none =>
    unless behavior.size == 2 && behavior[1]? == some (atLine 2 step) &&
        outcome == Json.mkObj [("kind", .str "matches")] do throw "ordinary line 2 match changed"
  | some d =>
    let delta := Json.mkObj [("path", .str s!"{d.field}.{d.index}"),
      ("seen", Surface.jint d.seen), ("spec", Surface.jint d.actual)]
    let why := Json.mkObj [("kind", .str "differs"), ("step", step), ("differences", .arr #[delta])]
    let miss := Json.mkObj [("from", initial), ("why", why)]
    unless behavior.size == 1 && outcome == Json.mkObj [("kind", .str "diverges"),
        ("line", Surface.jnat d.line), ("misses", .arr #[miss])] do
      throw "ordinary line 2 divergence changed"

def original (source : ByteArray) (g : Surface.Graph) (name : String)
    (diff : Option Difference) : IO Unit := do
  let wire ← IO.FS.readBinFile s!"{name}.changes.json"
  let report ← requireOk name (parseBytes (← IO.FS.readBinFile s!"{name}.ordinary.json"))
  requireOk name (ordinary name report diff)
  let e ← requireOk name (parseBytes wire >>= Wire.decode)
  let [a, b] := e.rows | throw (IO.userError s!"{name}: expected exactly two rows")
  unless a.line == 1 && a.number == "0" && a.origin == 2 do
    throw (IO.userError s!"{name}: row 1 changed")
  unless b.line == 2 && b.number == "1" && b.origin == a.origin + a.length + 3 do
    throw (IO.userError s!"{name}: row 2 changed")
  let replay := TraceChanges.check g modelName e toggled
  unless replay = (diff.map TraceChanges.Result.differs).getD .agrees do
    throw (IO.userError s!"{name}: replay {repr replay}")
  let answer := if diff.isSome then TraceFrontier.Answer.noMatch else .found toggled
  expect s!"{name} replay {repr replay}" (TraceWire.run source modelName wire 2) (.joined (.searched answer))

def invalidInputs (source wire : ByteArray) : IO Unit := do
  let test := fun bytes => TraceWire.run source modelName bytes 0
  expect "valid budget 0" (test wire) (.joined (.searched .inconclusive))
  let e ← requireOk "extent" (parseBytes wire >>= Wire.decode)
  let [a, b] := e.rows | throw (IO.userError "extent: expected two rows")
  let damaged := Wire.encode { e with rows := [a, { b with length := e.bytes }] }
  expect "row 2 extent budget 0" (test damaged.compress.toUTF8) (.malformedTrace "invalid row extent")
  expect "unsupported budget 0" (test (← IO.FS.readBinFile "late.changes.json"))
    (.joined (.unsupported .bounds))
  let j := Wire.encode e
  expect "wrong type" (test (j.setObjVal! "bytes" (.str "20")).compress.toUTF8)
    (.malformedTrace "Natural number expected")
  let wrongLabel := j.compress.replace "\"number\":\"1\"" "\"number\":1"
  expect "row 2 wrong type" (test wrongLabel.toUTF8) (.malformedTrace "String expected")
  expect "extra field" (test (j.setObjVal! "extra" .null).compress.toUTF8)
    (.malformedTrace "trace did not round-trip")
  let duplicate := j.compress.replace "\"bytes\":" "\"bytes\":0,\"bytes\":"
  let .malformedTrace why := test duplicate.toUTF8 | throw (IO.userError "duplicate key accepted")
  unless why.contains "duplicate object key" do throw (IO.userError why)
  IO.println s!"PASS duplicate {why}"
  let truncated := j.compress.toUTF8
  let .malformedTrace msg := test (truncated.extract 0 (truncated.size - 1))
    | throw (IO.userError "truncated JSON accepted")
  IO.println s!"PASS truncated {msg}"
  expect "invalid UTF-8" (test (ByteArray.mk #[255])) (.malformedTrace "invalid UTF-8")
  let graph ← requireOk "graph" (parseBytes source)
  let extra := (graph.setObjVal! "extra" .null).compress.toUTF8
  expect "graph extra field" (TraceWire.run extra modelName wire 2) (.malformedGraph "graph did not round-trip")

def branches (component : ByteArray) : IO Unit := do
  let source ← IO.FS.readBinFile "forked.json"
  let g ← requireOk "forked" (graphOf source)
  unless g.lowered.lookup "forked" == some none && g.lowered.lookup "still" == some none do
    throw (IO.userError "forked graph changed")
  let some (p, _) := TraceInput.loadLayout g "forked" | throw (IO.userError "forked load")
  unless p.starts = [start] do throw (IO.userError "forked row 1 start changed")
  unless legal.steps p start = [left, right] do throw (IO.userError "forked row 2 steps changed")
  let l ← IO.FS.readBinFile "left.changes.json"
  let r ← IO.FS.readBinFile "right.changes.json"
  let both ← IO.FS.readBinFile "mixed.changes.json"
  let fork := TraceWire.run source "forked"
  expect "left" (fork l 3) (.joined (.searched (.found [start, left])))
  expect "right" (fork r 3) (.joined (.searched (.found [start, right])))
  expect "mixed" (fork both 3) (.joined (.searched .noMatch))
  expect "mixed budget 2" (fork both 2) (.joined (.searched .inconclusive))
  expect "foreign trace" (TraceWire.run component modelName r 3) (.joined (.unsupported .field))
  expect "other model same layout" (TraceWire.run source "still" r 3) (.joined (.searched .noMatch))

def controls : IO Unit := do
  let source ← IO.FS.readBinFile "component.json"
  let g ← requireOk "component" (graphOf source)
  unless g.entry == entry && g.lowered.lookup modelName == some none do
    throw (IO.userError "component graph changed")
  let some (p, _) := TraceInput.loadLayout g modelName | throw (IO.userError "component load")
  unless p.starts = [toggle 0] do throw (IO.userError "component row 1 start changed")
  unless legal.steps p (toggle 0) = [toggle 1] do throw (IO.userError "component row 2 steps changed")
  original source g "hole_ok" none
  original source g "hole_bad" (some ⟨2, "n", 0, 4, 3⟩)
  original source g "component_ok" none
  original source g "component_bad" (some ⟨2, "n", 1, 2, 1⟩)
  invalidInputs source (← IO.FS.readBinFile "component_ok.changes.json")
  branches source

end F0.V11.TraceWire.Controls

def main : IO Unit := F0.V11.TraceWire.Controls.controls

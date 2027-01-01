import NativeOdds
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.NativeOdds.Tests

open Lean in
run_cmd do
  for root in [``OddsMany.report_sound, ``propose, ``certify, ``check, ``dispatch] do
    let axs ← collectAxioms root
    logInfo m!"AXIOMS {root} {axs.toList}"
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"

private def limits : Limits := ⟨10000, 10000, 67108864, 30000⟩

private def state (i : Int) : V := .con 0 [.int i]

-- For each position, [] requires a yes. Otherwise list the only legal
-- losing witnesses. Both starts lose the third question in second_start.
private def expectRows (g : Surface.Graph) (m : String) (starts : List Int)
    (want : List (List Int)) : IO Unit := do
  match h : readD g m with
  | .error _ => throw (.userError s!"unreadable {m}")
  | .ok c =>
    unless c.base.starts.length == starts.length && starts.all (fun i => mem (state i) c.base.starts) do
      throw (.userError s!"wrong starts for {m}")
    let .ok (t, es) := propose c limits | throw (.userError s!"no proposal for {m}")
    let .ok checked := certify (g := g) (m := m) c ⟨h, rfl⟩ t ⟨10000, 10000⟩ es
      | throw (.userError s!"no report for {m}")
    unless checked.rows.length == want.length do throw (.userError s!"answer count for {m}")
    for row in checked.rows, losses in want, i in [:want.length] do
      unless row.tag.place.position == 3 && row.tag.place.index == i do
        throw (.userError s!"wrong source occurrence for {m} at {i}")
      let ok := match row.out with
        | .holds [k] => decide (k = row.tag.place) && losses.isEmpty
        | .refuted k (.con 0 [.int n]) => decide (k = row.tag.place) && losses.contains n
        | _ => false
      unless ok do throw (.userError s!"wrong answer for {m} at {i}")
    IO.println s!"PASS {m} starts {starts}, allowed losses {want}"

-- Vary the decoded fixture before readD so the model, goals and every
-- occurrence are resolved together, including the new start set.
private def changeModel (g : Surface.Graph) (name : String)
    (edit : Surface.ModelItem → Surface.ModelItem) : Surface.Graph :=
  let change : Surface.Item → Surface.Item
    | .model m => .model (if m.name.text == name then edit m else m)
    | item => item
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map change⟩ } }

private def mutations (g : Surface.Graph) : IO Unit := do
  let m := "junction"
  match h : readD g m with
  | .error _ => throw (.userError "junction source")
  | .ok c =>
    let .ok (t, es) := propose c limits | throw (.userError "junction search")
    let [a,b,d,f] := es | throw (.userError "four proposals")
    let run := certify (g := g) (m := m) c ⟨h, rfl⟩ t ⟨10000, 10000⟩
    let .ok _ := run es | throw (.userError "junction report")
    for (name, altered) in [
        ("swapped", [b,a,d,f]), ("lost", [a,b,d]), ("invented", es ++ [a]),
        ("repeated occurrence", [a,b,d,a]),
        ("exchanged repeats", [f,b,d,a]),
        ("operator", [{a with tag := {a.tag with quantifier := .almostSurely}},b,d,f]),
        ("goal", [{a with tag := {a.tag with goal := a.tag.goal + 1}},b,d,f]),
        ("setting", [{a with tag := {a.tag with place := ⟨4,0⟩}},b,d,f]),
        ("missing ranks", [a,b,d,{f with ranks := ⟨.leaf, .leaf⟩}]),
        ("missing loss", [a,b,{d with loss := none},f]),
        ("wrong start", [a,b,{d with loss := some (state 2)},f]),
        ("winning start", [{a with loss := some (state 0)},b,d,f])] do
      let .error (.invalid _) := run altered | throw (.userError s!"accepted {name}")
      IO.println s!"REFUSED {name}"
    let hole : Tree := .node .leaf (state 0) (.node .leaf (state 1) .leaf)
    let .error (.invalid _) := certify (g := g) (m := m) c ⟨h, rfl⟩ hole ⟨10000, 10000⟩ es
      | throw (.userError "accepted missing successor")
    let .error (.invalid _) := certify (g := g) (m := m) c ⟨h, rfl⟩ t ⟨3, 5⟩ es
      | throw (.userError "accepted over-limit replay")
    for other in ["waiting", "second_start"] do
      match w : readD g other with
      | .error _ => throw (.userError s!"unreadable {other}")
      | .ok changed =>
        let .error (.invalid _) :=
          certify (g := g) (m := other) changed ⟨w, rfl⟩ t ⟨10000, 10000⟩ es
          | throw (.userError s!"accepted junction ranks for {other}")
        IO.println s!"REFUSED junction evidence for {other}"

-- Exercise the typed checker after frame decoding. The Rust caller and
-- NativeMain separately own digest, raw JSON and transport validation.
private def fixtureState : V → Lean.Json
  | .con 0 [.int i] => Lean.Json.mkObj [("k", Lean.toJson (0 : Nat)), ("a", Lean.toJson [i])]
  | _ => .null

private def expectField (obj : Lean.Json) (name : String) (want : Lean.Json) : IO Unit := do
  let .ok actual := obj.getObjVal? name | throw (.userError s!"missing {name}")
  unless actual == want do throw (.userError s!"wrong {name}")

private def checkScope (g : Surface.Graph) (r : RequestBytes) (m : String) (code : UInt32)
    (omitted : List (String × Nat)) (assumptions invariants : Nat) (deadlock : Bool) : IO Unit := do
  let .ok (bytes, status) := check {r with model := m} g fixtureState
    | throw (.userError s!"no reply for {m}")
  unless status == code do throw (.userError s!"wrong exit for {m}")
  let some text := String.fromUTF8? bytes | throw (.userError "reply encoding")
  let .ok obj := Lean.Json.parse text | throw (.userError "reply JSON")
  expectField obj "schema_version" (Lean.toJson r.schemaVersion)
  expectField obj "request_id" (.str r.requestId)
  expectField obj "model" (.str m)
  expectField obj "omitted" (Lean.toJson omitted)
  expectField obj "assumptions" (Lean.toJson assumptions)
  expectField obj "invariants" (Lean.toJson invariants)
  expectField obj "deadlock" (.bool deadlock)
  IO.println s!"PASS {m} scope and exit {code}"

private def requests (g : Surface.Graph) (r : RequestBytes) : IO Unit := do
  let run := fun x => check x g fixtureState
  for bad in [{r with schemaVersion := 10}, {r with requestId := ""}, {r with files := []},
      {r with entry := r.entry ++ ".other"}, {r with graphBytes := ByteArray.empty},
      {r with model := "absent"}] do
    let .error (.invalid "probability request") := run bad
      | throw (.userError "accepted malformed probability request")
  let .error (.unsupported "probability settings") := run {r with model := "empty_steps"}
    | throw (.userError "empty steps were not refused at settings")
  let .error (.unsupported "probability source") := run {r with model := "empty_refinements"}
    | throw (.userError "empty refinements were not refused by the reader")
  let .error (.unsupported _) := run {r with model := "missing"}
    | throw (.userError "accepted zero questions")
  for bad in ["undefined_goal", "broken_last"] do
    let .error (.unsupported "probability goal fault") := run {r with model := bad}
      | throw (.userError s!"expected a goal fault with no answers for {bad}")
  IO.println "REFUSED malformed bindings, ineligible models and undefined goals"

  -- Junction has three states and six outcomes, including duplicate
  -- self-loops. Four questions reserve 17 slices of at least 88 bytes.
  let tight : Limits := ⟨3, 6, 17 * 88, 30000⟩
  let .ok (_, 1) := run {r with limits := tight} | throw (.userError "tight junction")
  for (l, expected) in [
      ({tight with maxStates := 2}, "probability states"),
      ({tight with maxSteps := 1}, "probability steps"),
      ({tight with maxSteps := 5}, "probability steps"),
      ({tight with budget := 1}, "probability graph bytes"),
      ({tight with budget := tight.budget - 1}, "rank budget"),
      ({tight with maxStates := 10001}, "probability limits")] do
    let .error (.exhausted why) := run {r with limits := l}
      | throw (.userError s!"expected exhaustion for {expected}")
    unless why == expected do throw (.userError s!"expected {expected}, got {why}")
    IO.println s!"REFUSED {why} with no answers"
  checkScope g r "checked_defaults" 0 [] 0 0 true
  checkScope g r "explicit_checks" 1 [] 1 2 false
  checkScope g r "omitted" 1 [("expect",4), ("inductive",5), ("hidden",6)] 0 0 false

#eval show IO Unit from do
  let graph ← IO.FS.readFile "questions.spock.json"
  let .ok g := Lean.Json.parse graph >>= Surface.decodeGraph | throw (.userError "source graph")
  let [src] := g.files | throw (.userError "expected the single-file fixture")
  let bytes ← IO.FS.readBinFile "questions.spock"
  let r : RequestBytes := ⟨11, "fixture", g.entry, [⟨src.path, bytes, ""⟩],
    graph.toUTF8, "junction", .plain, limits⟩
  expectRows g "junction" [0] [[], [], [0], []]
  expectRows g "waiting" [0] [[], [0], [0], []]
  expectRows g "separate" [0] [[], []]
  -- The right exit is possible from both starts, the left only from 0.
  let both := changeModel g "separate" fun m =>
    { m with base := m.base.map fun b => { b with text := "second_start" } }
  expectRows both "separate" [0,2] [[2], []]
  -- Inherit junction's four questions but retain disjoint's two arms.
  -- Both left outcomes hit the same arm. They cannot pay for the other.
  let disjoint := changeModel g "separate" fun m =>
    { m with entries := m.entries.filter (fun e => F0.Modules.key e != "properties") }
  expectRows disjoint "separate" [0] [[], [0], [0], []]
  expectRows g "second_start" [0,2] [[2], [2], [0,2], [2]]
  expectRows g "one_losing_start" [0,2] [[2], [2]]
  expectRows g "checked_defaults" [0] [[], []]
  expectRows g "first_no" [0] [[0], [], []]
  expectRows g "middle_no" [0] [[], [0], []]
  expectRows g "last_no" [0] [[], [], [0]]
  expectRows g "singleton" [0] [[]]
  mutations g
  requests g r

end F0.V11.Compiled.NativeOdds.Tests

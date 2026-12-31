import CheckExpectTrace
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ExpectChecks

open SourceDraft (Scope)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``ExpectError, ``ExpectDecision, ``expectPosition, ``traceError,
      ``checkExpectTrace, ``checkExpectTrace_sound, ``checkExpectTrace_scope] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def same : ExpectDecision → ExpectDecision → Bool
  | .refused a, .refused b => decide (a = b)
  | .violation i xs j, .violation k ys l => decide (i = k ∧ xs = ys ∧ j = l)
  | _, _ => false

def describe : ExpectDecision → String
  | .refused why => s!"refused {repr why}"
  | .violation i xs j => s!"omit expect@{i}, predicateFalse {j}, {xs.length} states last first"

def expect (g : Surface.Graph) (m test : String) (echo : Scope) (tr : List V) (slot : Nat)
    (want : ExpectDecision) (limit : Nat := 5) : IO Unit := do
  let name := s!"{g.entry}::{m} {test} limit={limit}"
  IO.println s!"EXPECT {name} {describe want}"
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let got := checkExpectTrace g m limit echo tr slot
  unless same got want do throw (IO.userError s!"FAIL {name} actual {describe got}")
  IO.println s!"PASS {name} actual {describe got}"

def projected (i : Nat) : Scope := .Projected ("expect", i) []

/-- Both notification lists must record the eviction. -/
def cache (entries : List V) (weight : Int) (reply : Nat) (notices : List V) : V :=
  .con 0 [.list entries, .int entries.length, .int weight, .con reply [], .list notices, .list notices]

def writes : IO Unit := do
  let g ← fixture "write_options.spock"
  let resident := V.con 0 [.con 0 [], .int 1, .int 2]
  let peer := V.con 0 [.con 1 [], .int 1, .int 2]
  let evicted := V.con 0 [.con 0 [], .int 1, .con 1 []]
  let first := cache [] 0 0 []
  let last := cache [peer] 2 1 [evicted]
  let tr := [last, cache [resident] 2 1 [], first]
  let m := "seek_normal"
  let sc := projected 5
  expect g m "eviction" sc tr 1 (.violation 5 tr 1) 3
  expect g m "forged full" .Full tr 1 (.refused .staleScope)
  expect g m "shifted position" (projected 4) tr 1 (.refused .staleScope)
  expect g m "extra echoed omission" (.Projected ("expect", 5) [("inductive", 6)])
    tr 1 (.refused .staleScope)
  expect g m "range slot" sc tr 0 (.refused .wrongSlot)
  expect g m "reversed" sc tr.reverse 1 (.refused .endpoint)
  expect g m "truncated start" sc (tr.take 2) 1 (.refused .trail)
  expect g m "missing edge" sc [last, first] 1 (.refused .trail)
  expect g m "no witness" sc [] 1 (.refused .emptyTrace)
  expect g m "one short" sc tr 1 (.refused .limit) 2
  let .ok (plan, _) := prepare g "seek_equal" | throw (IO.userError "seek_equal plan")
  unless SourceDraft.omitted plan == [("step_properties", 4), ("expect", 5)] do
    throw (IO.userError "substitution must retain expect@5 and add step_properties@4")
  expect g "seek_equal" "substituted model" sc tr 1 (.refused .extraOmissions)

def boundaries : IO Unit := do
  let g ← fixture "boundary.spock"
  let tr := [V.con 0 [.int 1], V.con 0 [.int 0]]
  let sc := projected 3
  expect g "single" "different position" sc tr 0 (.violation 3 tr 0)
  expect g "plain" "no expectation" sc tr 0 (.refused .noOmission)
  expect g "lemma_only" "inductive instead" sc tr 0 (.refused .otherSetting)
  expect g "extra" "also inductive" sc tr 0 (.refused .extraOmissions)
  expect g "filtered" "even an admitting filter" sc tr 0 (.refused .filters)
  expect g "pending" "identity refinement" sc tr 0 (.refused .pending)

/-- Untrusted bounded witness generation, only in the controls. -/
def findTrace (p : Program) : Nat → List V → V → Option (List V)
  | 0, _, _ => none
  | n + 1, rest, v =>
    match p.look v with
    | .ok (_, some (.predicateFalse _)) => some (v :: rest)
    | .ok (ws, none) => ws.findSome? (findTrace p n (v :: rest))
    | _ => none

def locks : IO Unit := do
  let g ← fixture "wait_for_deadlock.spock"
  let m := "unordered_locks"
  let .ok p := read g m | throw (IO.userError "lock program")
  let some tr := p.starts.findSome? (findTrace p 5 []) | throw (IO.userError "missing wait cycle")
  unless tr.length == 5 do throw (IO.userError "expected two acquisitions and two waits")
  expect g m "wait cycle" (projected 5) tr 0 (.violation 5 tr 0)
  expect g m "lost acquisition" (projected 5) (tr.take 4) 0 (.refused .trail)

end F0.V11.Compiled.ExpectChecks

open F0.V11.Compiled.ExpectChecks in
def main : IO Unit := do
  writes
  boundaries
  locks

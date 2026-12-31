import ConfinedLoop
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ConfinedLoop

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Label, ``Witness, ``Evidence, ``outcome,
      ``Reason, ``spendValue, ``spendForm, ``preflight, ``reserve,
      ``Room, ``Room.debit, ``requireFilter, ``EdgeKind, ``inspectEdge,
      ``inspectTrace, ``inspectLoop, ``replay, ``replay_sound, ``Summary,
      ``Sound, ``Result, ``view, ``check, ``check_sound] do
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

def requireTest (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS {name}"


-- An ordinary client must not be able to construct or change the answer.
set_option linter.unusedVariables false in
example {g m e} (r : Result g m e) (s : Summary) : True := by
  fail_if_success have := @Result.mk
  fail_if_success have : Result g m e := { r with payload := s }
  fail_if_success have : Result g m e := { r with view := s }
  trivial

set_option linter.unusedVariables false in
example {g m e} (s : Summary) (h : Sound g m e s) : True := by
  fail_if_success have : Result g m e := ⟨s, h⟩
  fail_if_success have : Result g m e := { payload := s, certified := h }
  trivial

def expect (g : Surface.Graph) (m label : String) (e : Evidence)
    (refusal : Option Reason := none) (fuel := 1000000) : IO Unit := do
  let t ← IO.monoMsNow
  let got ← match check g m e fuel with
    | .error why => pure (some why)
    | .ok r => do
      let s := view r
      unless !s.evidence.filters.isEmpty && decide (s.evidence.filters = e.filters) &&
          decide (some s.omitted = e.omissions) && decide (s.evidence.place = e.place) do
        throw (IO.userError s!"{m} lost scope")
      pure none
  let elapsed := (← IO.monoMsNow) - t
  requireTest s!"{m} {label} expected={repr refusal} got={repr got} {elapsed}ms"
    (decide (got = refusal) && elapsed < 30000)

def x (i : Int) : V := .con 0 [.int i]
def cut (name : String) (pos := 2) : Label := (("constraints", pos), name)
def forward (pos : Nat) : Label := (("step_constraints", pos), "forward")
def stand : Witness := .loop ⟨[], x 0, []⟩

-- confined.spock:104-122. Ordinary check --ignore-expect exits 13 on
-- circles_unfair, 0 on circles. At zero, advance is continuously enabled.
def circles (g : Surface.Graph) : IO Unit := do
  let e : Evidence := ⟨⟨4, 0⟩, [cut "inside"], some [], stand⟩
  let run := fun label e reason => expect g "circles_unfair" label e reason
  run "standing" e none
  expect g "circles" "same standing loop" { e with
    omissions := some [("fairness", 3), ("properties", 4)] } (some .fairness)
  run "shifted" { e with place := ⟨5, 0⟩ } (some .position)
  run "index" { e with place := ⟨4, 1⟩ } (some .position)
  run "missing" { e with filters := [] } (some .count)
  run "unqualified" { e with omissions := none } (some .scope)
  run "wrong start" { e with witness := .loop ⟨[], x 1, []⟩ } (some .start)
  run "no return" { e with witness := .loop ⟨[], x 0, [x 1]⟩ } (some .closure)
  run "no edge" { e with witness := .loop ⟨[], x 0, [x 2]⟩ } (some .edge)
  run "reaches two" { e with witness := .loop ⟨[], x 0, [x 1, x 2]⟩ } (some .property)
  expect g "free" "no constraint" { e with filters := [], place := ⟨3, 0⟩ } (some .plain)
  expect g "circles_unfair" "reserve" e (some .limit) 22
  run "length" { e with witness := .loop ⟨[], x 0, List.replicate 10000 (x 0)⟩ } (some .limit)
  let huge := (List.range 32).foldl (fun v _ => V.list [v, v]) (x 0)
  expect g "circles_unfair" "shared value" { e with witness := .loop ⟨[], huge, []⟩ }
    (some .limit) 1024
  let large := (List.range 32).foldl (fun p _ => Form.and p p) (Form.atom 0)
  requireTest "shared formula" (spendForm 128 1024 large).isNone
  let deep := (List.range 130).foldl (fun v _ => V.list [v]) (x 0)
  run "depth" { e with witness := .loop ⟨[], deep, []⟩ } (some .limit)
  let r : Room := ⟨100, 1⟩
  requireTest "duplicate fanout" (match r.debit [x 1, x 1] 1 with | .error .limit => true | _ => false)
  requireTest "filter cross product" (match r.debit [x 1] 101 with | .error .limit => true | _ => false)

-- confined.spock:55-65,125-138. Ordinary exits 13 (stutters, barred,
-- alone) and 12 (exits). A finite failure can occur at the boundary.
def boundaries (g : Surface.Graph) : IO Unit := do
  let e : Evidence := ⟨⟨3, 0⟩, [cut "zero"], some [], stand⟩
  expect g "stutters" "inside" e
  expect g "stutters" "excluded successor" { e with witness := .loop ⟨[x 0], x 1, []⟩ } (some .stateFilter)
  expect g "exits" "boundary" { e with witness := .trace [x 1, x 0] }
  expect g "exits" "forged start" { e with witness := .trace [x 1] } (some .start)
  expect g "exits" "forged target" { e with witness := .trace [x 2, x 0] } (some .edge)
  expect g "exits" "no failure" { e with witness := .trace [x 0] } (some .trace)
  expect g "alone" "quit disabled" ⟨⟨4, 0⟩, [cut "low"], some [], stand⟩
  let b : Evidence := ⟨⟨3, 1⟩, [forward 2], some [("properties", 3)], .loop ⟨[x 0, x 1], x 2, []⟩⟩
  expect g "barred" "two never returns" b
  expect g "barred" "excluded return edge" { b with witness := .loop ⟨[], x 0, [x 1, x 2]⟩ } (some .stepFilter)
  expect g "barred" "finite step failure" { b with place := ⟨3, 2⟩, witness := .trace [x 0, x 2, x 1, x 0] }

-- two_cuts in justfile, ordinary exit 13 on gets_to_two. Both state
-- methods share a slot. The second property and fairness stay open.
def labels (g : Surface.Graph) : IO Unit := do
  let a := cut "inside"
  let b := cut "low"
  let c := forward 5
  let e : Evidence := ⟨⟨4, 0⟩, [a,b,c], some [("fairness", 3), ("properties", 4)], stand⟩
  expect g "two_cuts" "ordered" e
  expect g "two_cuts" "drop" { e with filters := [a,c] } (some .count)
  expect g "two_cuts" "swap" { e with filters := [b,a,c] } (some .filters)
  expect g "two_cuts" "replace" { e with filters := [a,a,c] } (some .filters)
  expect g "two_cuts" "step slot" { e with filters := [a,b,forward 2] } (some .filters)
  expect g "two_cuts" "promote" { e with omissions := some [] } (some .scope)

def logState (tx : List Nat) (a b c : Int) : V :=
  .con 0 [.list (tx.map fun i => .con i []),
    .list [.con 0 [.con 0 [], .int a], .con 0 [.con 1 [], .int b], .con 0 [.con 2 [], .int c]]]

-- replicated_log.spock:204-253, corpus 241-244. Ordinary exits 13 for convergence
-- throughout. Keep n1 one transaction ahead. Each reduction by n3 drops
-- the oldest transaction. In B alternate writes to serve both transactions.
def logs (g : Surface.Graph) : IO Unit := do
  let start := logState [] 0 0 0
  let head := logState [0] 1 0 0
  let loop := fun tail => Witness.loop ⟨[start], head, tail⟩
  let e : Evidence := ⟨⟨6, 0⟩, [cut "constraint" 5], some [], loop []⟩
  expect g "stuttering" "241" e
  let pair := fun i j => [logState [i,j] 2 0 0, logState [i,j] 2 1 0]
  let fair : Evidence := ⟨⟨7, 0⟩, [cut "constraint" 6], some [], loop (pair 0 0)⟩
  expect g "insufficiently_fair_a" "242" fair
  expect g "insufficiently_fair_b" "243" { fair with
    witness := loop (pair 0 1 ++ [logState [1] 1 0 0] ++ pair 1 0) }
  -- execute_tx_and_reduction does not take the raw execute_tx action.
  -- If n3 always reduces, it is enabled forever without taking its turn.
  expect g "insufficiently_fair_c" "244 always reduce on n3" fair (some .fairness)
  -- Alternate reducers. Each lagging node now also executes a raw step.
  expect g "insufficiently_fair_c" "244" { fair with
    witness := loop (pair 0 0 ++ [head, logState [0,0] 2 0 0, logState [0,0] 2 0 1]) }
  -- Ordinary Spock's distinct loop also closes with a reduction by n3.
  expect g "insufficiently_fair_c" "244 ordinary" { fair with
    witness := loop ([logState [0] 1 1 0, logState [0,0] 2 1 0, logState [0,0] 2 1 1] ++ pair 0 0) }

end F0.V11.Compiled.ConfinedLoop

open F0.V11.Compiled.ConfinedLoop in
def main : IO Unit := do
  let g ← fixture "confined.spock"
  circles g
  boundaries g
  labels (← fixture "extra.spock")
  logs (← fixture "replicated_log.spock")

import StepBehavior
import V11TemporalSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.StepBehavior

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Evidence, ``Result, ``Reason, ``duties,
      ``emptyFairness, ``slots, ``productError, ``replay,
      ``replay_sound, ``steps_sound, ``checkRead, ``check,
      ``check_sound] do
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

def context (g : Surface.Graph) (m : String) : IO BehaviorContext := do
  match readB g m with
  | .error why => throw (IO.userError s!"{m}: {Search.describeIn g why}")
  | .ok c => return c

def proposal (c : BehaviorContext) (t : Tree) (ps : List (Occurrence × Products)) : Evidence :=
  ⟨t, c.refined.steps.setting, c.model.expansion.instances, c.model.views, ps⟩

/-- One exploration of the program. Products use the same states and fair ways.
The split into conjuncts stays inside each source occurrence. -/
def generate (c : BehaviorContext) : IO Evidence := do
  let .closed vs := Search.exploreR c.fair.whole 10000
    | throw (IO.userError "no closed proposal")
  let ways := Search.waysOf c.temporal vs
  let ps ← c.judged.mapM fun j => do
    let parts ← j.form.conjuncts.mapM fun f => do
      let .holds p := Search.judge (onePart c.temporal j f) vs ways { j with form := f }
        | throw (IO.userError s!"no product at {Search.occurrenceText j.at_}")
      pure p
    pure (j.at_, Products.parts parts)
  IO.println s!"states={vs.length} parts={c.judged.map (·.form.conjuncts.length)}"
  return proposal c (build vs) ps

def expect (g : Surface.Graph) (m label : String) (e : Evidence) (why : Option Reason) : IO Unit := do
  let actual := match check g m e with
    | .error reason => some reason
    | .ok _ => none
  requireTest s!"{m} {label} expected={repr why} actual={repr actual}" (decide (why = actual))

def occurrences (position count : Nat) : List Occurrence :=
  (List.range count).map (⟨position, ·⟩)

/-- A reader check, with no proposal search. -/
def resolved (g : Surface.Graph) (m : String) (c : BehaviorContext) (steps : Option Listing)
    (keys weak : List Occurrence) : IO Unit := do
  let r := duties c
  let positions := r.lists.model.map (·.at_)
  let names := r.steps.map (fun s => (s.position, s.names))
  IO.println s!"{m} steps={repr names} keys={r.keys.map Search.occurrenceText} weak={positions.map Search.occurrenceText}"
  requireTest s!"{m} exact duties" <|
    decide (r.steps = steps ∧ r.keys = keys ∧ positions = weak) &&
    r.lists.model.all (!·.strong) && r.lists.views.isEmpty &&
    (slots c (proposal c .leaf [])).isNone &&
    BehaviorStatementV11.describes g m .Full [] r.steps [] r.lists
      c.program.scope (.holds r.keys [])

def clock : IO Unit := do
  -- hour_clock.spock:57-64. Two occurrences, one weak action. The second
  -- occurrence expands over all twelve hours (37-40), not twelve new slots.
  let g ← fixture "hour_clock.spock"
  let c ← context g "live"
  resolved g "live" c none (occurrences 3 2) (occurrences 2 1)
  requireTest "clock conjuncts" (c.judged.map (·.form.conjuncts.length) == [1, 12])
  let e ← generate c
  expect g "live" "complete" e none
  let [a, (k, .parts (_ :: ps))] := e.products | throw (IO.userError "clock products")
  expect g "live" "second missing" { e with products := [a] } (some .missing)
  expect g "live" "conjunct missing" { e with products := [a, (k, .parts ps)] } (some .product)
  expect g "live" "order" { e with products := e.products.reverse } (some .order)
  expect g "live" "weak changed to strong"
    { e with fairness := e.fairness.map fun i => { i with strong := true } } (some .fairness)

def ddmin : IO Unit := do
  -- ddmin.spock:318-351. Inherit 3 invariants, monotone, eventually(is_done),
  -- and all five weak actions. Only the constants change.
  let g ← fixture "ddmin.spock"
  let m := "ddmin_dual_minimal"
  let c ← context g m
  resolved g m c (some ⟨7, ["monotone"]⟩) (occurrences 8 1) (occurrences 9 5)
  requireTest "inherited state duties" (c.program.invariants.length == 3)
  let e ← generate c
  expect g m "complete" e none
  expect g m "step slot missing" { e with steps := none } (some .stepSlots)
  expect g m "goal missing" { e with products := [] } (some .missing)
  for other in ["ddmin_monotone", "ddmin_stateful", "ddmin_tight_budget"] do
    resolved g other (← context g other) (some ⟨7, ["monotone"]⟩) (occurrences 8 1) (occurrences 9 5)

def otherReaders : IO Unit := do
  -- coffee_can.spock:96-110, sync_termination_detection.spock:99-114,
  -- yo_yo.spock:199-207. Only resolution here, not model checking.
  let coffee ← fixture "coffee_can.spock"
  resolved coffee "hundred_beans" (← context coffee "hundred_beans")
    (some ⟨4, ["monotonic_decrease", "loop_invariant"]⟩) (occurrences 6 2) (occurrences 5 1)
  let sync ← fixture "sync_termination_detection.spock"
  resolved sync "seven" (← context sync "seven") none (occurrences 7 2) (occurrences 4 1)
  let yo ← fixture "yo_yo.spock"
  resolved yo "five_nodes" (← context yo "five_nodes") (some ⟨5, ["no_new_source"]⟩)
    (occurrences 6 1) (occurrences 7 1)

def cycle : IO Unit := do
  -- cycle.spock:3-22 in the recipe. Both states are small and every edge changes
  -- n. No fairness setting. Both copies of stays_small must be answered.
  let g ← fixture "cycle.spock"
  let c ← context g "cycle"
  resolved g "cycle" c (some ⟨3, ["changes"]⟩) (occurrences 4 2) []
  let e ← generate c
  expect g "cycle" "complete" e none
  let [a,b] := e.products | throw (IO.userError "duplicates")
  expect g "cycle" "dropped duplicate" { e with products := [a] } (some .missing)
  expect g "cycle" "repeated position" { e with products := [a,a] } (some .order)
  expect g "cycle" "swapped duplicates" { e with products := [b,a] } (some .order)
  expect g "cycle" "extra" { e with products := [a,b,a] } (some .extra)
  expect g "cycle" "start missing" { e with states := .leaf } (some .starts)
  -- Lines 23-35. For back only the step predicate changes. Both products still
  -- pass, and the only failing edge is the return to the initial state.
  let d ← context g "back"
  let zero := V.con 0 [.int 0]
  let one := V.con 0 [.int 1]
  requireTest "only return edge fails with valid products" <|
    d.refined.steps.keeps zero one && !d.refined.steps.keeps one zero &&
    (d.program.edges one).any (·.same zero) && (d.program.starts.any (·.same zero)) &&
    (replay d.temporal e.states (duties d).keys e.products).isNone
  expect g "back" "return edge" { e with steps := d.refined.steps.setting } (some .edge)
  expect g "unsafe_state" "invariant" e (some .closure)
  expect g "unsafe_goal" "second false" e (some .product)
  expect g "no_steps" "explicit empty" { e with steps := some ⟨3, []⟩ } (some .emptySteps)
  expect g "no_goals" "explicit empty" { e with products := [] } (some .noProperties)
  expect g "no_starts" "empty initial action" e (some .reader)
  expect g "vacant" "binder without instances" e (some .vacant)
  expect g "empty_fair" "explicit empty" e (some .emptyFairness)
  expect g "omitted" "unanswered expect" e (some .omitted)
  -- Lines 36-44. Absent settings allow the pure temporal reading. Explicit
  -- slots, including duplicates and an unjudged second entry, cannot vanish.
  let plain ← context g "plain"
  resolved g "plain" plain none (occurrences 2 2) []
  expect g "plain" "pure temporal" (← generate plain) none
  expect g "duplicate_step" "duplicate name rejected at admission" e (some .reader)
  let double ← context g "double_step"
  expect g "double_step" "both steps" { e with steps := double.refined.steps.setting } none
  expect g "double_step" "second step missing" e (some .stepSlots)
  expect g "unfinished" "unsupported past operator" e (some .openProperty)
  expect g "filtered" "constraints" e (some .constraints)
  let s ← context g "stopped"
  let h ← generate s
  requireTest "closed dead end" (clean s.program h.states h.states && (s.program.edges zero).isEmpty)
  expect g "stopped" "fair stutter" h none
  let (k, .parts (p :: ps)) :: rest := h.products | throw (IO.userError "stutter proof")
  let broken := (k, Products.parts ({ p with ways := .leaf } :: ps))
  expect g "stopped" "no fair ways" { h with products := broken :: rest } (some .continuation)


  -- Lines 45-50. Keep the position, strength, tree and proposal fixed. Fair
  -- next forces a visit to 1. Fair halt allows stuttering at 0 forever.
  let progress ← context g "progress"
  let fair ← generate progress
  expect g "progress" "fair next" fair none
  expect g "changed" "fair halt" fair (some .product)

end F0.V11.Compiled.StepBehavior

open F0.V11.Compiled.StepBehavior in
def main : IO Unit := do
  clock
  ddmin
  cycle
  otherReaders

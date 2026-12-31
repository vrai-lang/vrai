import HistoryInherit
import HistoryStep
import CanonicalQuote
import V11Cert
import Lean.Util.CollectAxioms

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.HistoryInherit.Controls
open Surface

def fieldGraph : Graph := inputGraph% "field.json"
def keyedGraph : Graph := inputGraph% "keyed.json"

def refusal (g : Graph) (name : String) : String :=
  match HistoryGoalReader.read g name with
  | .error (.admission why) => why
  | _ => "unexpected result"

open Lean in
run_cmd do
  for (g, name) in [(fieldGraph, "field_bad"), (keyedGraph, "keyed_bad")] do
    logInfo m!"Original reader {name}: {refusal g name}"

theorem uncomposed :
    refusal fieldGraph "field_bad" = "a model with a base" ∧
    refusal keyedGraph "keyed_bad" = "a model with a base" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def variants : Graph := inputGraph% "variants.json"

-- Item 6 is the parent, item 7 the child. The first entry in the child
-- replaces the second slot. The normalized entries omit the type binding.
structure Binding where
  lineage : List (String × Nat)
  slots : List (Models.Key × Models.Origin)
  kept : List Nat
  covers : Nat
  handler : String
  binding : Nat
  field : Nat
  key : Option Ty
  effect : String
  method : String
  predicate : Nat
  constants : List (String × Ty × V)

def binding (g : Graph) (name : String) : Option Binding := do
  let s ← (HistoryInherit.read g name).toOption
  let [row] := s.reader.stages.rows | none
  let carrier := row.carrier
  return ⟨s.composition.lineage.map (fun p => (p.1.name.text, p.2)),
    s.composition.slots.map (fun slot => (Models.key slot.entry, slot.origin)),
    s.reader.source.normal.kept, s.reader.stages.position, carrier.binding.handler,
    carrier.binding.position, carrier.index, carrier.key, row.stage.owner,
    row.stage.method, row.predicate, s.reader.source.env.consts⟩

def expected (stem : String) (key : Option Ty) (child : Bool) : Binding :=
  let parent := stem ++ "_ok"
  let bad := stem ++ "_bad"
  let writer : Models.Origin := if child then .model bad 7 0 else .model parent 6 1
  ⟨[(parent, 6)] ++ (if child then [(bad, 7)] else []),
    [(.handler ["Counter"], .model parent 6 0), (.binding "CAP", writer),
     (.setting "init", .model parent 6 2), (.setting "next", .model parent 6 3),
     (.setting "covers", .model parent 6 4)],
    [1, 2, 3, 4], 4, "Meter", 0, 1, key, "Counter", "ready", 0,
    [("CAP", .int, .int (if child then 0 else 1))]⟩

theorem writers :
    binding fieldGraph "field_ok" = some (expected "field" none false) ∧
    binding fieldGraph "field_bad" = some (expected "field" none true) ∧
    binding keyedGraph "keyed_ok" = some (expected "keyed" (some .bool) false) ∧
    binding keyedGraph "keyed_bad" = some (expected "keyed" (some .bool) true) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

-- Same goal and effective slot, new writer. Comparing only the slot
-- number, names, predicate or behavior would miss this replacement.
def replacement : Binding :=
  let old := expected "field" none true
  { old with lineage := old.lineage ++ [("replacement", 8)]
             slots := old.slots.take 4 ++ [(.setting "covers", .model "replacement" 8 0)] }

theorem override_writer : binding variants "replacement" = some replacement := kernel_rfl%

def problem (name : String) : Option Models.Error :=
  match HistoryInherit.read variants name with
  | .error (.composition why) => some why
  | _ => none

theorem invalid_bases :
    problem "missing" = some .unknownModel ∧ problem "cycle_a" = some .cycle :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def meter (n : Int) : V := .con 0 [.int n]
def scalar (n : Int) : V := .con 0 [.int n, meter n]
def keyed (n : Int) : V :=
  .con 0 [.int n, .list [pairOf (.bool false) (meter 0), pairOf (.bool true) (meter n)]]

def keys : List (Option V) := [some (.bool false), some (.bool true)]

-- Start from the evaluator's own nonempty result. A fault, a gap, an
-- empty frontier or an extra state cannot match either expected sample.
structure Sample where
  initial : V
  successor : V
  call : HistoryGoalReader.Outcome
  observations : List (SourceSem.Res V × SourceSem.Res Bool)

def sample (g : Graph) (name : String) (queries : List (Option V)) : Option Sample := do
  let s ← (HistoryInherit.read g name).toOption
  let r := s.reader
  let [goal] := r.goals | none
  let [v] := r.program.starts | none
  let .ok ([w], none) := r.program.look v | none
  return ⟨v, w, HistoryStep.step r v w ⟨"State::next", []⟩,
    [v, w].flatMap fun state => queries.map fun key =>
      (HitRead.locate goal state key, HitRead.read goal state key)⟩

def low : SourceSem.Res V × SourceSem.Res Bool := (.ok (meter 0), .ok false)
def high : SourceSem.Res V × SourceSem.Res Bool := (.ok (meter 1), .ok true)

theorem successors :
    sample fieldGraph "field_ok" [none] = some ⟨scalar 0, scalar 1, .hit, [low, high]⟩ ∧
    sample fieldGraph "field_bad" [none] = some ⟨scalar 0, scalar 0, .hit, [low, low]⟩ ∧
    sample keyedGraph "keyed_ok" keys = some ⟨keyed 0, keyed 1, .hit, [low, low, low, high]⟩ ∧
    sample keyedGraph "keyed_bad" keys = some ⟨keyed 0, keyed 0, .hit, [low, low, low, low]⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def trace (g : Graph) (name : String) (v w : V) (key : Option V) :
    Option HistoryGoalReader.Outcome := do
  let s ← (HistoryInherit.read g name).toOption
  return s.reader.outcome [v, w] [⟨1, 1, key⟩]

-- Deliberately lose the child override. Use exactly the same candidate
-- path, offset and key as the strong check.
def weak (g : Graph) (name : String) (v w : V) (key : Option V) :
    Option HistoryGoalReader.Outcome := do
  let [file] := g.files | none
  let [child] := Handle.modelsOf name file.ast.items | none
  let parent ← child.base
  let r ← (HistoryGoalReader.read g parent.text).toOption
  return r.outcome [v, w] [⟨1, 1, key⟩]

theorem parent_hits :
    trace fieldGraph "field_ok" (scalar 0) (scalar 1) none = some .hit ∧
    trace keyedGraph "keyed_ok" (keyed 0) (keyed 1) (some (.bool true)) = some .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_parent :
    trace fieldGraph "field_bad" (scalar 0) (scalar 1) none = some .miss ∧
    weak fieldGraph "field_bad" (scalar 0) (scalar 1) none = some .hit ∧
    trace keyedGraph "keyed_bad" (keyed 0) (keyed 1) (some (.bool true)) = some .miss ∧
    weak keyedGraph "keyed_bad" (keyed 0) (keyed 1) (some (.bool true)) = some .hit :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

-- A false observation on a valid edge explains this witness alone.
theorem false_on_loop :
    trace fieldGraph "field_bad" (scalar 0) (scalar 0) none = some (.predicateFalse 0) ∧
    trace keyedGraph "keyed_bad" (keyed 0) (keyed 0) (some (.bool false)) =
      some (.predicateFalse 0) ∧
    trace keyedGraph "keyed_bad" (keyed 0) (keyed 0) (some (.bool true)) =
      some (.predicateFalse 0) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``entries, ``read_sound, ``uncomposed, ``writers, ``override_writer, ``invalid_bases,
      ``successors, ``parent_hits, ``reject_parent, ``false_on_loop] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HistoryInherit.Controls

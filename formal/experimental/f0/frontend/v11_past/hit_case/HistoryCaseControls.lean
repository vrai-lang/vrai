import HistoryCase
import CanonicalQuote
import V11Cert
import Lean.Util.CollectAxioms

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.HistoryCase
open HistoryGoalReader

deriving instance Lean.FromJson, Lean.ToExpr for Input
deriving instance Lean.FromJson, Lean.ToExpr for Stage
deriving instance Lean.FromJson, Lean.ToExpr for Record
deriving instance Lean.FromJson, Lean.ToExpr for Declaration
deriving instance Lean.ToExpr for Export

def decode (doc : Lean.Json) : Except String Export := do
  let saved ← doc.getObjValAs? Record "saved"
  let reported ← doc.getObjValAs? Record "reported"
  let declarations ← doc.getObjValAs? (List Declaration) "declarations"
  let bytes ← doc.getObjValAs? (List Nat) "sourceBytes"
  let values ← (← doc.getObjVal? "states").getArr?
  return ⟨saved, reported, declarations, bytes, ← values.toList.mapM V.ofJson⟩

elab "historyExport% " path:str : term => do
  let raw ← IO.FS.readFile path.getString
  return Lean.toExpr (← IO.ofExcept (Lean.Json.parse raw >>= decode))

namespace Controls
open Surface

def fieldGraph : Graph := inputGraph% "field_ok.json"
def keyedGraph : Graph := inputGraph% "keyed_ok.json"
def ladderGraph : Graph := inputGraph% "ladder_ok.json"
def forkGraph : Graph := inputGraph% "fork.json"
def genericGraph : Graph := inputGraph% "generic.json"

def scalar : Export := historyExport% "field_ok.case"
def keyed : Export := historyExport% "keyed_ok.case"
def ladderCase : Export := historyExport% "ladder_ok.case"
def fork : Export := historyExport% "fork.case"
def crossed : Export := historyExport% "crossed.case"

theorem field_checked : Accepted fieldGraph "field_ok" scalar :=
  check_sound (g := fieldGraph) (name := "field_ok") (e := scalar) kernel_rfl%

theorem keyed_checked : Accepted keyedGraph "keyed_ok" keyed :=
  check_sound (g := keyedGraph) (name := "keyed_ok") (e := keyed) kernel_rfl%

theorem ladder_checked : Accepted ladderGraph "ladder_ok" ladderCase :=
  check_sound (g := ladderGraph) (name := "ladder_ok") (e := ladderCase) kernel_rfl%

theorem fork_checked : Accepted forkGraph "m" fork :=
  check_sound (g := forkGraph) (name := "m") (e := fork) kernel_rfl%

theorem repeated_zero :
    fork.hits.map (fun h => (h.depth, h.offset)) = [(0, 0), (0, 0), (1, 1), (1, 2)] :=
  kernel_rfl%

-- Ignore the saved metadata and input labels. Keep all actual state
-- transitions, positions and predicates.
def statesOnly (g : Graph) (name : String) (e : Export) : Outcome :=
  match HistoryGoalReader.read g name with
  | .ok r => r.outcome e.states e.hits
  | .error _ => .miss

def relabel (e : Export) : Export :=
  { e with saved := { e.saved with inputs := e.saved.inputs.map fun x =>
      { x with action := "State::twin" } } }

theorem reject_action :
    check fieldGraph "field_ok" (relabel scalar) = .unsupported (.frame "case and trace") ∧
    statesOnly fieldGraph "field_ok" (relabel scalar) = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def stale (e : Export) : Export :=
  let old := "self.#value >= 1"
  { e with saved := { e.saved with describes := old }
           reported := { e.reported with describes := old }
           declarations := e.declarations.map fun d => { d with body := old } }

theorem reject_body :
    check fieldGraph "field_ok" (stale scalar) = .unsupported (.frame "case and trace") ∧
    statesOnly fieldGraph "field_ok" (stale scalar) = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def wrongArg (e : Export) : Export :=
  { e with saved := { e.saved with inputs := e.saved.inputs.map fun x =>
      { x with args := [1] } } }

theorem reject_argument :
    check fieldGraph "field_ok" (wrongArg scalar) = .unsupported (.frame "case and trace") ∧
    statesOnly fieldGraph "field_ok" (wrongArg scalar) = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- Mutate the two stage lists together. Comparing only those lists
-- would accept even a missing or duplicated repeated observation.
def edit (e : Export) (f : List Stage → List Stage) : Export :=
  { e with saved := { e.saved with stages := f e.saved.stages }
           reported := { e.reported with stages := f e.reported.stages } }

def doubled := edit fork fun ss => ss.take 1 ++ ss
def missing := edit fork fun ss => ss.drop 1

theorem reject_doubled :
    check forkGraph "m" doubled = .unsupported (.frame "case and trace") ∧
    (doubled.saved == doubled.reported) = true := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_missing :
    check forkGraph "m" missing = .unsupported (.frame "case and trace") ∧
    (missing.saved == missing.reported) = true := ⟨kernel_rfl%, kernel_rfl%⟩

def exchange (e : Export) :=
  edit e fun ss => ss.map fun s => { s with key := s.key.map (!·) }

-- Existential replacement of the recorded key would rescue this case.
def eitherKey (e : Export) : Bool :=
  [false, true].any fun b =>
    match statesOnly keyedGraph "keyed_ok"
        (edit e fun ss => ss.map fun s => { s with key := some b }) with
    | .hit => true
    | _ => false

theorem reject_key :
    check keyedGraph "keyed_ok" (exchange keyed) = .predicateFalse 0 ∧
    eitherKey (exchange keyed) = true := ⟨kernel_rfl%, kernel_rfl%⟩

def shifted := edit ladderCase fun
  | [a, b] => [{ a with input_index := 0, depth := 0 }, { b with depth := 2 }]
  | _ => []

def finalOnly (g : Graph) (name : String) (e : Export) : SourceSem.Res Bool :=
  match HistoryGoalReader.read g name, e.states.getLast?, e.hits.getLast? with
  | .ok r, some v, some h =>
    match r.readers.getLast? with
    | some goal => if Nat.beq (h.offset + 1) e.states.length then goal v h.key else .ok false
    | none => .ok false
  | _, _, _ => .ok false

theorem reject_offset :
    check ladderGraph "ladder_ok" shifted = .predicateFalse 0 ∧
    finalOnly ladderGraph "ladder_ok" shifted = .ok true := ⟨kernel_rfl%, kernel_rfl%⟩

def early := edit fork fun
  | [a, b, c, d] => [a, b, { c with depth := 0, input_index := 0 }, { d with depth := 2 }]
  | _ => []

theorem reject_later :
    check forkGraph "m" early = .predicateFalse 2 ∧
    finalOnly forkGraph "m" early = .ok true := ⟨kernel_rfl%, kernel_rfl%⟩

-- The intermediate state is the other run's start(1), whose monitor
-- passes started but from which finish is disabled.
def stagesOnly (e : Export) : SourceSem.Res Bool :=
  match HistoryGoalReader.read forkGraph "m" with
  | .ok r => HitChain.observe e.states 0 r.readers e.hits
  | _ => .ok false

theorem reject_crossed :
    check forkGraph "m" crossed = .miss ∧ stagesOnly crossed = .ok true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def query (key : V) (weaken : Bool) : Outcome :=
  match HistoryGoalReader.read keyedGraph "keyed_ok", keyed.hits with
  | .ok r, [h] =>
    let k := if weaken then h.key else some key
    diagnose r keyed.states [{ h with key := k }]
  | _, _ => .miss

theorem reject_type :
    query (.int 0) false = .unsupported (.frame "history key or arity") ∧
    query (.int 0) true = .hit := ⟨kernel_rfl%, kernel_rfl%⟩

-- Remove only the false pair from the real endpoint. This is a lookup
-- control, with no assertion that this partial map is reachable.
def lookupPartial (key : Bool) (fallback : Bool) : SourceSem.Res Bool :=
  match HistoryGoalReader.read keyedGraph "keyed_ok", keyed.states.getLast? with
  | .ok r, some (.con 0 [n, .list [_, last]]) =>
    match r.goals with
    | [goal] =>
      let s := V.con 0 [n, .list [last]]
      let k := some (V.bool key)
      if keyFits goal k then
        match HitRead.read goal s k with
        | .fault => if fallback then HitRead.read goal s (some (.bool true)) else .fault
        | result => result
      else .ok false
    | _ => .ok false
  | _, _ => .ok false

theorem reject_absent :
    lookupPartial false false = .fault ∧ lookupPartial false true = .ok true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def forgetSpecialization (g : Graph) : Graph :=
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map fun
      | .struct st => .struct { st with typeParams := [] }
      | .impl i => .impl { i with tyArgs := [] }
      | .model m => .model { m with entries := m.entries.map fun
          | .type p ts (.mk (.path q _) sp) loc => .type p ts (.mk (.path q []) sp) loc
          | entry => entry }
      | item => item⟩ } }

theorem reject_generic :
    check genericGraph "field_ok" scalar = .unsupported (.frame "history source") ∧
    statesOnly (forgetSpecialization genericGraph) "field_ok" scalar = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``hit_iff, ``false_sound, ``rows_sound, ``observed_sound, ``check_sound,
      ``HitChain.check_sound, ``HitRead.read_sound, ``goals_sound, ``slot_sound, ``linked_sound,
      ``field_checked, ``keyed_checked, ``ladder_checked, ``fork_checked, ``repeated_zero,
      ``reject_action, ``reject_argument, ``reject_body, ``reject_doubled, ``reject_missing,
      ``reject_key, ``reject_offset, ``reject_later, ``reject_crossed, ``reject_type, ``reject_absent,
      ``reject_generic] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end Controls
end F0.V11.HistoryCase

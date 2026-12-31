import HistoryStep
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

-- Keep the exporter, replay and quoted packet separate. This edits the
-- two quoted input lists only, after the ordinary CLI checks have run.
def bothInputs (e : Export) (f : List Input → List Input) : Export :=
  { e with saved := { e.saved with inputs := f e.saved.inputs }
           reported := { e.reported with inputs := f e.reported.inputs } }

def firstArgs (args : List Int) := bothInputs fork fun
  | a :: rest => { a with args := args } :: rest
  | [] => []

theorem fork_argument_boundary :
    fork.saved.inputs.map Input.args = [[2], []] ∧
    (firstArgs [1]).saved.inputs.map Input.args = [[1], []] ∧
    (firstArgs [1]).reported.inputs.map Input.args = [[1], []] ∧
    check forkGraph "m" (firstArgs [1]) = .hit :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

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

-- Exchange the key, then replace only the first label in both records.
-- The state-only diagnostic still explains the key at offset one.
def invented := bothInputs (exchange keyed) fun
  | x :: xs => { x with action := "State::missing" } :: xs
  | [] => []

def unresolvedFirst : Bool :=
  match HistoryGoalReader.read keyedGraph "keyed_ok", invented.saved.inputs with
  | .ok r, x :: _ => (HistoryStep.resolve r x).isNone
  | _, _ => false

theorem false_label_boundary :
    invented.saved.inputs.map Input.action = ["State::missing"] ∧
    invented.reported.inputs.map Input.action = ["State::missing"] ∧
    check keyedGraph "keyed_ok" invented = .predicateFalse 0 ∧ unresolvedFirst = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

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

theorem field_steps : HistoryStep.Accepted fieldGraph "field_ok" scalar :=
  HistoryStep.check_sound (g := fieldGraph) (name := "field_ok") (e := scalar) kernel_rfl%

theorem keyed_steps : HistoryStep.Accepted keyedGraph "keyed_ok" keyed :=
  HistoryStep.check_sound (g := keyedGraph) (name := "keyed_ok") (e := keyed) kernel_rfl%

theorem ladder_steps : HistoryStep.Accepted ladderGraph "ladder_ok" ladderCase :=
  HistoryStep.check_sound (g := ladderGraph) (name := "ladder_ok") (e := ladderCase) kernel_rfl%

theorem fork_steps : HistoryStep.Accepted forkGraph "m" fork :=
  HistoryStep.check_sound (g := forkGraph) (name := "m") (e := fork) kernel_rfl%

-- The other seed really is a possible first result of start(1).
-- Use only that edge, never the spliced continuation as a witness.
def otherSeed : Outcome :=
  match HistoryGoalReader.read forkGraph "m", (firstArgs [1]).saved.inputs,
      fork.states, crossed.states with
  | .ok r, x :: _, v :: _, _ :: w :: _ => HistoryStep.step r v w x
  | _, _, _, _ => .miss

theorem reject_seed :
    HistoryStep.check forkGraph "m" (firstArgs [1]) = .miss ∧
    check forkGraph "m" (firstArgs [1]) = .hit ∧ otherSeed = .hit :=
  ⟨kernel_rfl%, fork_argument_boundary.2.2.2, kernel_rfl%⟩

def firstCall (label : String) (args : List Int) := bothInputs fork fun
  | _ :: rest => ⟨label, args⟩ :: rest
  | [] => []

-- The whole model next action also permits this result. Compatibility
-- with both names cannot recover a unique historical label.
theorem compatible_next :
    HistoryStep.check forkGraph "m" (firstCall "State::next" []) = .hit :=
  kernel_rfl%

def unsupportedCall (e : Export) : Prop :=
  HistoryStep.check forkGraph "m" e = .unsupported (.frame "history action") ∧
  check forkGraph "m" e = .hit

theorem reject_unknown : unsupportedCall (firstCall "State::missing" [2]) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_owner : unsupportedCall (firstCall "Book::record" [2]) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_receiver : unsupportedCall (firstCall "State::init" []) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_arity : unsupportedCall (firstArgs []) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_lower : unsupportedCall (firstArgs [0]) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_upper : unsupportedCall (firstArgs [3]) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def transposed := bothInputs fork List.reverse
def twice := bothInputs fork fun xs => xs.take 1 ++ xs.take 1

theorem reject_transposed :
    HistoryStep.check forkGraph "m" transposed = .miss ∧ check forkGraph "m" transposed = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_second :
    HistoryStep.check forkGraph "m" twice = .miss ∧ check forkGraph "m" twice = .hit :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def shortInputs := bothInputs fork fun xs => xs.take 1
def longInputs := bothInputs fork fun xs => xs ++ xs.take 1

theorem reject_short :
    HistoryStep.check forkGraph "m" shortInputs = .unsupported (.frame "case and trace") ∧
    statesOnly forkGraph "m" shortInputs = .hit := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_long :
    HistoryStep.check forkGraph "m" longInputs = .unsupported (.frame "case and trace") ∧
    statesOnly forkGraph "m" longInputs = .hit := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_invented :
    HistoryStep.check keyedGraph "keyed_ok" invented = .unsupported (.frame "history action") ∧
    check keyedGraph "keyed_ok" invented = .predicateFalse 0 :=
  ⟨kernel_rfl%, false_label_boundary.2.2.1⟩

theorem keyed_false : HistoryStep.BoundFalse keyedGraph "keyed_ok" (exchange keyed) 0 :=
  HistoryStep.false_sound (g := keyedGraph) (name := "keyed_ok") (e := exchange keyed)
    (j := 0) kernel_rfl%

theorem early_false :
    early.hits.map (fun h => (h.depth, h.offset)) = [(0, 0), (0, 0), (0, 0), (2, 2)] ∧
    HistoryStep.BoundFalse forkGraph "m" early 2 :=
  ⟨kernel_rfl%, HistoryStep.false_sound (g := forkGraph) (name := "m") (e := early)
    (j := 2) kernel_rfl%⟩

-- The false predicate is at init. Even a bad last call is significant.
def earlySeed := bothInputs early fun
  | x :: xs => { x with args := [1] } :: xs
  | [] => []

theorem reject_early_seed :
    HistoryStep.check forkGraph "m" earlySeed = .miss ∧
    check forkGraph "m" earlySeed = .predicateFalse 2 ∧
    earlySeed.saved.inputs = (firstArgs [1]).saved.inputs ∧ otherSeed = .hit :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, reject_seed.2.2⟩

def earlyTwice := bothInputs early fun xs => xs.take 1 ++ xs.take 1

theorem reject_early_last :
    HistoryStep.check forkGraph "m" earlyTwice = .miss ∧
    check forkGraph "m" earlyTwice = .predicateFalse 2 :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def earlyShort := bothInputs early fun xs => xs.take 1

-- Exercise the walk's own length check independently of aligned.
def incomplete (e : Export) : Outcome :=
  match HistoryGoalReader.read forkGraph "m", e.states with
  | .ok r, v :: vs => HistoryStep.walk r v vs e.saved.inputs
  | _, _ => .fault

theorem reject_incomplete :
    HistoryStep.check forkGraph "m" earlyShort = .unsupported (.frame "case and trace") ∧
    incomplete earlyShort = .miss ∧ statesOnly forkGraph "m" earlyShort = .predicateFalse 2 :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def atInit : Export :=
  let e := edit scalar fun ss => ss.map fun s => { s with depth := 0, input_index := 0 }
  bothInputs { e with states := e.states.take 1 } fun _ => []

theorem zero_steps : HistoryStep.BoundFalse fieldGraph "field_ok" atInit 0 :=
  HistoryStep.false_sound (g := fieldGraph) (name := "field_ok") (e := atInit)
    (j := 0) kernel_rfl%

-- Synthetic graph and packet for the Lean reader. Replace State.next with
-- self.stay(2, 1) and link stay(self, x: Int, y: Nat) { require x / y == x; self }.
-- This lets the program stutter cleanly while a recorded stay(2, 0) faults.
def stayMethods (f : FnItem) : List FnItem :=
  if f.name.text != "next" then [f] else
  let param := fun (n t : String) =>
    Param.mk ⟨n, default⟩ (.mk (.path ⟨[⟨t, default⟩], default⟩ []) default) default
  let ref := fun (n : String) => Expr.mk (.path ⟨[⟨n, default⟩], default⟩) default
  let selfExpr := Expr.mk .selfValue default
  let div := Expr.mk (.binary .div (ref "x") (ref "y")) default
  let guardExpr := Expr.mk (.binary .eq div (ref "x")) default
  let label : Ident := ⟨"stay", default⟩
  let call := Expr.mk (.method selfExpr label
    [.mk none (.mk (.int 2) default), .mk none (.mk (.int 1) default)]) default
  [{ f with body := .mk [] call default },
   { f with name := label, params := [param "x" "Int", param "y" "Nat"],
            body := .mk [.require guardExpr default] selfExpr default }]

def stayGraph : Graph :=
  { fieldGraph with files := fieldGraph.files.map fun f => { f with ast := ⟨f.ast.items.map fun
      | .impl i => .impl { i with items := i.items.flatMap stayMethods }
      | item => item⟩ } }

def stay (x y : Int) : Export :=
  bothInputs { scalar with states := atInit.states ++ atInit.states } fun _ =>
    [⟨"State::stay", [x, y]⟩]

theorem stutter : HistoryStep.BoundFalse stayGraph "field_ok" (stay 2 1) 0 :=
  HistoryStep.false_sound (g := stayGraph) (name := "field_ok") (e := stay 2 1)
    (j := 0) kernel_rfl%

def refusedStay (x y : Int) (reason : Outcome) : Prop :=
  HistoryStep.check stayGraph "field_ok" (stay x y) = reason ∧
  check stayGraph "field_ok" (stay x y) = .predicateFalse 0

theorem reject_swapped : refusedStay 1 2 .miss := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_fault : refusedStay 2 0 .fault := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_negative_nat : refusedStay 0 (-1) (.unsupported (.frame "history action")) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem int_limits :
    HistoryStep.check stayGraph "field_ok" (stay (-9223372036854775808) 1) = .predicateFalse 0 ∧
    HistoryStep.check stayGraph "field_ok" (stay 9223372036854775807 1) = .predicateFalse 0 :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_underflow :
    refusedStay (-9223372036854775809) 1 (.unsupported (.frame "history action")) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_overflow :
    refusedStay 9223372036854775808 1 (.unsupported (.frame "history action")) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``hit_iff, ``false_sound, ``rows_sound, ``observed_sound, ``check_sound,
      ``HitChain.check_sound, ``HitRead.read_sound, ``goals_sound, ``slot_sound, ``linked_sound,
      ``field_checked, ``keyed_checked, ``ladder_checked, ``fork_checked, ``repeated_zero,
      ``reject_action, ``reject_argument, ``reject_body, ``reject_doubled, ``reject_missing,
      ``reject_key, ``reject_offset, ``reject_later, ``reject_crossed, ``reject_type, ``reject_absent,
      ``reject_generic, ``fork_argument_boundary, ``HistoryStep.binding_sound,
      ``HistoryStep.containsResult_sound, ``HistoryStep.step_sound, ``HistoryStep.onHit_sound, ``HistoryStep.walk_sound,
      ``HistoryStep.check_sound, ``field_steps, ``keyed_steps, ``ladder_steps, ``fork_steps,
      ``compatible_next, ``reject_seed, ``reject_unknown, ``reject_owner, ``reject_receiver,
      ``reject_arity, ``reject_lower, ``reject_upper, ``reject_transposed, ``reject_second,
      ``reject_short, ``reject_long, ``HistoryStep.false_sound, ``false_label_boundary,
      ``reject_invented, ``keyed_false, ``early_false, ``reject_early_seed, ``reject_early_last,
      ``reject_incomplete, ``zero_steps, ``stutter, ``reject_swapped, ``reject_fault,
      ``reject_negative_nat, ``int_limits, ``reject_underflow, ``reject_overflow] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end Controls
end F0.V11.HistoryCase

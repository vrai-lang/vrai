import HistoryGoalReader
import CanonicalQuote
import V11Cert
import Lean.Util.CollectAxioms

/- Fresh parser trees from the check recipe. The quotation elaborator
supplies only literals. All observations below reduce in the kernel. -/
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.HistoryGoalReader.Controls
open Surface

def direct : Graph := inputGraph% "direct.json"
def keyed : Graph := inputGraph% "keyed.json"
def partialBook : Graph := inputGraph% "partial.json"
def duplicate : Graph := inputGraph% "duplicate.json"
def collision : Graph := inputGraph% "alias.json"
def twoFields : Graph := inputGraph% "two.json"
def visible : Graph := inputGraph% "visible.json"
def actionClash : Graph := inputGraph% "action.json"
def specialized : Graph := inputGraph% "specialized.json"
def genericGoal : Graph := inputGraph% "generic.json"
def nonPath : Graph := inputGraph% "expression.json"
def wrongFirst : Graph := inputGraph% "shadow.json"
def extraSetting : Graph := inputGraph% "extra.json"

def book (n : Int) : V := .con 0 [.int n]
def state (n : Int) (value : V) : V := .con 0 [.int n, value]
def initial := state 0 (book 2)
def table := V.list [pairOf (.bool false) (book 2), pairOf (.bool true) (book 2)]
def here (key : Option V) : HitChain.Hit := ⟨0, 0, key⟩
def stay (key : Option V) := [here key, here key, here key]
def advance : List HitChain.Hit := [here none, ⟨1, 1, none⟩, ⟨0, 1, none⟩]

def witness (g : Graph) (xs : List V) (hits : List HitChain.Hit) : Outcome :=
  match HistoryGoalReader.read g "m" with
  | .ok r => r.outcome xs hits
  | .error _ => .unsupported (.frame "reader")

def positions (g : Graph) : Option (Nat × List (String × Nat × Nat × Nat)) := do
  let r ← (HistoryGoalReader.read g "m").toOption
  return (r.stages.position, r.stages.rows.map fun row =>
    (row.stage.method, row.carrier.binding.position, row.carrier.index, row.predicate))

theorem repeated :
    positions direct = some (3, [("ready", 1, 1, 0), ("full", 1, 1, 1), ("ready", 1, 1, 0)]) :=
  kernel_rfl%

theorem ordered_hits :
    witness direct [initial, state 1 (book 2)] advance = .hit := kernel_rfl%

theorem zero_depth :
    witness direct [initial] (stay none) = .hit := kernel_rfl%

theorem keyed_ordered :
    witness keyed [state 0 table]
      [here (some (.bool false)), here (some (.bool true)), here (some (.bool false))] = .hit :=
  kernel_rfl%

def otherBinding : Option (String × Nat) := do
  let r ← (HistoryGoalReader.read direct "other").toOption
  let [row] := r.stages.rows | none
  return (row.carrier.binding.handler, row.predicate)

theorem other_model : otherBinding = some ("Other", 2) := kernel_rfl%

/- Each negative theorem pairs the actual rejection with a weaker rule
on the same input. The relaxations below are confined to this module. -/

def status (g : Graph) (name : String := "m") : String :=
  match HistoryGoalReader.read g name with
  | .ok _ => "ok"
  | .error (.admission why) => why
  | .error (.gap (.frame why)) => why
  | .error _ => "other refusal"

def editItems (g : Graph) (edit : List Item → List Item) : Graph :=
  { g with files := g.files.map fun f => { f with ast := ⟨edit f.ast.items⟩ } }

-- Last declaration loses, even if it was an alias. The fixtures put
-- only the conflicting declaration after the two models.
def firstWins (g : Graph) := status (editItems g fun items =>
  match items.getLast? with
  | some (.type t) => if (structs items.dropLast t.name.text).isEmpty then items else items.dropLast
  | some (.struct st) =>
    if (structs items.dropLast st.name.text).isEmpty then items else items.dropLast
  | _ => items)

theorem reject_duplicate_owner :
    status duplicate = "a type declared twice" ∧ firstWins duplicate = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_alias :
    status collision = "a type declared twice" ∧ firstWins collision = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- Ignore a second declaration of ready if it is an action.
def functionsOnly (g : Graph) := status (editItems g fun items => items.map fun
  | .impl i => .impl { i with items := i.items.filter fun f =>
      !(f.kind == .action && f.name.text == "ready") }
  | item => item)

theorem reject_action :
    status actionClash = "impl Reads for Book: other operations" ∧ functionsOnly actionClash = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- First-match lookup and type correctness alone do not imply that
-- there is exactly one carrier or that it is ghost.
def looseSlot (g : Graph) (checkCount : Bool) : Bool := Id.run do
  let .ok s := prepare g "m" | return false
  let [st] := structs s.file.ast.items s.world.owner | return false
  let (f, i) :: rest := carriers st "Reads" | return false
  if checkCount && !rest.isEmpty then return false
  if !checkCount && !f.name.text.startsWith "#" then return false
  let some owner := s.world.handler? "Reads" | return false
  let some d := declAt s.env owner | return false
  return (HitLayout.check s.env s.world.owner i f.name.text d none).isSome

theorem reject_two_fields :
    status twoFields = "effect field" ∧ looseSlot twoFields false = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_visible :
    status visible = "non-ghost carrier" ∧ looseSlot visible true = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def eraseArgs (g : Graph) := status (editItems g fun items => items.map fun
  | .struct st => .struct { st with typeParams := [] }
  | .impl i => .impl { i with tyArgs := [] }
  | .model m => .model { m with entries := m.entries.map fun
      | .type p ts (.mk (.path q _) sp) loc => .type p ts (.mk (.path q []) sp) loc
      | e => e }
  | item => item)

theorem reject_specialized :
    status specialized = "generic binding" ∧ eraseArgs specialized = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def fallback (g : Graph) (name : String) : String :=
  match g.models with
  | first :: _ => status g (if g.models.contains name then name else first)
  | [] => "absent"

theorem reject_missing :
    status direct "missing" = "no such model" ∧ fallback direct "missing" = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def editModel (g : Graph) (edit : List ModelEntry → List ModelEntry) :=
  status (editItems g fun items => items.map fun
    | .model m => .model { m with entries := edit m.entries }
    | item => item)

-- Ignore type arguments on a goal, or skip a non-path goal.
def loosePaths (g : Graph) := editModel g fun es => es.map fun
  | .set k (.mk (.seq xs) ls) sp => .set k (.mk (.seq (xs.filterMap fun
      | .mk (.genericPath p _ (some b)) loc =>
        some (Expr.mk (.path ⟨p.segments ++ [b], loc⟩) loc)
      | x@(.mk (.path _) _) => some x
      | _ => none)) ls) sp
  | e => e

theorem reject_generic_path :
    status genericGoal = "history path" ∧ loosePaths genericGoal = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_expression :
    status nonPath = "history path" ∧ loosePaths nonPath = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def listsOnly (g : Graph) := editModel g fun es => es.filter fun
  | .set k (.mk (.bool _) _) _ => k.text != "covers"
  | _ => true

theorem reject_wrong_first :
    status wrongFirst = "covers assignment" ∧ listsOnly wrongFirst = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def ignoreFairness (g : Graph) := editModel g fun es => es.filter fun
  | .set k _ _ => k.text != "fairness"
  | _ => true

theorem reject_unread_setting :
    status extraSetting = "model entry" ∧ ignoreFairness extraSetting = "ok" :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- Challenge the actual checks used to make a row. The reader itself
-- has no parameter through which to inject a layout or a predicate.
def layoutTrial (g : Graph) (owner : String) (key : Option Ty) : Bool × Bool := Id.run do
  let .ok s := prepare g "m" | return (false, false)
  let .ok c := resolve s "Reads" | return (false, false)
  let some d := declAt s.env owner | return (false, false)
  let gate := fun receiver k =>
    (HitLayout.check s.env s.world.owner c.index c.field.name.text receiver k).isSome
  -- Erase the claimed receiver identity or the particular Map key type.
  let weak := if owner != c.binding.handler then uniqueStruct s.env owner && gate c.receiver key
    else key.isSome && c.key.isSome && gate d c.key
  return (gate d key, weak)

theorem reject_handler : layoutTrial direct "Other" none = (false, true) := kernel_rfl%
theorem reject_key_type : layoutTrial keyed "Book" (some .int) = (false, true) := kernel_rfl%

def functionTrial (g : Graph) : Bool × Bool := Id.run do
  let .ok s := prepare g "m" | return (false, false)
  let .ok c := resolve s "Reads" | return (false, false)
  let .ok i := functionNamed s.env c.binding.handler "full" | return (false, false)
  let some f := s.env.funcs[i]? | return (false, false)
  return (HitBinding.check s.env c.binding.handler c.receiver "ready" i,
    f.owner == c.binding.handler && HitBinding.eligible s.env c.binding.handler f.item)

theorem reject_substitution : functionTrial direct = (false, true) := kernel_rfl%

def listTrial (g : Graph) (edit : HitSelection.Stage → HitSelection.Stage →
    HitSelection.Stage → List HitSelection.Stage) : Bool × Bool := Id.run do
  let .ok r := HistoryGoalReader.read g "m" | return (false, false)
  let stages := r.stages.rows.map (·.stage)
  let [a, b, c] := stages | return (false, false)
  let proposed := edit a b c
  let req : HitSelection.Request :=
    ⟨r.stages.position, r.stages.entrySpan, r.stages.listSpan, proposed⟩
  let strict := match HitSelection.check r.source.file.ast "m" req with
    | .ok () => true
    | _ => false
  let included := fun (xs ys : List HitSelection.Stage) =>
    xs.all fun x => ys.any fun y => x.owner == y.owner && x.method == y.method
  return (strict, included proposed stages && included stages proposed)

theorem reject_reorder : listTrial direct (fun a b c => [b, a, c]) = (false, true) := kernel_rfl%
theorem reject_drop : listTrial direct (fun a b _ => [a, b]) = (false, true) := kernel_rfl%
theorem reject_stale :
    listTrial direct (fun a b c => [a, b, { c with span := a.span }]) = (false, true) := kernel_rfl%

-- An observation-only check loses the edge between the two segments.
def splice := [initial, state 2 (book 2)]
def observations (g : Graph) (xs : List V) (hs : List HitChain.Hit) : SourceSem.Res Bool :=
  match HistoryGoalReader.read g "m" with
  | .ok r => HitChain.observe xs 0 r.readers hs
  | .error _ => .ok false

theorem reject_splice :
    witness direct splice advance = .miss ∧ observations direct splice advance = .ok true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- A weak checker substitutes the first goal for every goal or searches
-- for a convenient map key instead of using the one in the witness.
def substitute (g : Graph) (xs : List V) (hs : List HitChain.Hit) (first : Bool) :
    SourceSem.Res Bool :=
  match HistoryGoalReader.read g "m" with
  | .ok r => match r.readers with
    | [] => .ok false
    | f :: _ => HitChain.check r.program (r.readers.map fun goal =>
        if first then f else fun v _ => goal v (some (.bool false))) xs hs
  | .error _ => .ok false

def low := [state 0 (book 1)]
theorem reject_false :
    witness partialBook low (stay none) = .predicateFalse 1 ∧
    substitute partialBook low (stay none) true = .ok true := ⟨kernel_rfl%, kernel_rfl%⟩

def absent := stay (some (.int 0))
theorem reject_fault :
    witness keyed [state 0 table] absent = .fault ∧
    substitute keyed [state 0 table] absent false = .ok true := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reject_missing_key :
    witness keyed [state 0 table] (stay none) = .unsupported (.frame "carrier path") ∧
    substitute keyed [state 0 table] (stay none) false = .ok true := ⟨kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``slot_sound, ``goals_sound, ``linked_sound,
      ``history_sound, ``HitLayout.check_sound, ``HitSelection.check_sound,
      ``HitBinding.check_sound, ``HitRead.read_sound, ``HitChain.check_sound,
      ``repeated, ``ordered_hits, ``zero_depth,
      ``keyed_ordered, ``other_model, ``reject_duplicate_owner,
      ``reject_alias, ``reject_action, ``reject_two_fields,
      ``reject_visible, ``reject_specialized, ``reject_missing,
      ``reject_generic_path, ``reject_expression, ``reject_wrong_first,
      ``reject_unread_setting, ``reject_handler, ``reject_key_type,
      ``reject_substitution, ``reject_reorder, ``reject_drop,
      ``reject_stale, ``reject_splice, ``reject_false,
      ``reject_fault, ``reject_missing_key] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HistoryGoalReader.Controls

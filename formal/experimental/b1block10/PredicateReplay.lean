import PredicateExports
import ActionReplay
import PredicateControls

namespace B1.V1.Methods.Exports
open Surface F0029 Receiver Actions.Exports

set_option maxRecDepth 32768
set_option maxHeartbeats 14000000
set_option pp.maxSteps 100

theorem orders :
    (output .jugs).methods.map Machine.Function.key = ["not_solved"] ∧
    (output .jugs).functions.map Machine.Function.key = ["min"] ∧
    (output .reservoir).methods.map Machine.Function.key = ["unused","level"] ∧
    (output .reservoir).predicates.map Prod.fst = ["unused","level"] ∧
    (output .reservoir).functions.map Machine.Function.key = ["clamp","fill"] ∧
    (input .reservoir).invs.map (·.member.text) = ["level","level"] ∧
    (output .reservoir).helpers = [] ∧ (output .jugs).helpers = [] := by
  repeat' first | apply And.intro | rfl'

def observe (ps : List (String × Machine.Term)) (key : String) {cs} (σ : State cs) :=
  (ps.lookup key).map fun t => t.eval 0 (ambient σ)

-- A swap can preserve keys, order and result types. Distinct values
-- discriminate a swapped unused body at the very same state.
def swapped (ps : List (String × Machine.Term)) :=
  match ps with
  | [(a,x),(b,y)] => [(a,y),(b,x)]
  | _ => []

theorem bodies :
    let ps := (output .reservoir).predicates
    let σ := bin 1 false 2
    observe ps "unused" σ = some (.ok (.bool false)) ∧
    observe ps "level" σ = some (.ok (.bool true)) ∧
    (swapped ps).map Prod.fst = ["unused","level"] ∧
    observe (swapped ps) "level" σ = some (.ok (.bool false)) ∧
    observe ps "next" σ = none ∧
    observe (output .jugs).predicates "not_solved" (jug 4 3) = some (.ok (.bool false)) ∧
    observe (output .jugs).predicates "not_solved" (jug 0 0) = some (.ok (.bool true)) := by
  dsimp only
  repeat' first | apply And.intro | rfl'

-- An actual table, with no default for a failed read or missing body.
theorem alarm :
    let result := Machine.resolveInline Alarm.original.items Alarm.input
    let read := fun σ : State Alarm.cs =>
      result.toOption.bind fun p => observe p.predicates "quiet" σ
    read (Alarm.state false 1) = some (.ok (.bool true)) ∧
    read (Alarm.state true 1) = some .err ∧
    read (Alarm.state true 0) = some (.ok (.bool true)) :=
  ⟨by rfl',by rfl',by rfl'⟩

end B1.V1.Methods.Exports

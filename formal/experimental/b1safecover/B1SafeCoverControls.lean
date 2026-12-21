import B1SafeCoverExamples

namespace B1.V1.Scheduled.Cover.Controls
open Examples F0029 RustSearch Pipeline.Lowering

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

-- All edits below are typed test data, never additional VM observations.
def applyCheck := check admission loaded

theorem counts :
    shape [] 0 = false ∧ applyCheck [] 0 = false ∧
    applyCheck rows (count + 1) = false ∧
    (rows ++ rows).length = 6 ∧ shape (rows ++ rows) 6 = false ∧
    (CertifiedRun.cover loaded (rows ++ rows)).isOk = true ∧
    applyCheck (rows ++ rows) 6 = false := by decide +kernel

-- The remaining rows are individually clean and contain the start.
-- Deleting the last frontier removes the only successor of the second row.
def short := rows.take 2

theorem missing :
    shape short 2 = true ∧ RowAdapter.aligned admission.header program short = true ∧
    short.all (CertifiedRun.row loaded) = true ∧
    Certificate273.closure loaded short = false ∧
    Finite.accepts admission.core (.closure (index program short)) = false ∧
    (sourceRows program short).map (SourceSem.checkSafe graph call.model) = some false ∧
    applyCheck short 2 = false := by decide +kernel

def extra (used : Int) (flush : Bool) (room : Int) :=
  SpockIR.Val.struct program.state [.int used,.bool flush,.int room]

-- Closure allows a clean extra state. The observed VM count remains
-- three and cannot be attached to this four-entry cover.
def larger := extra 1 true 1 :: rows

theorem superset :
    Evidence admission program loaded larger 4 ∧ applyCheck larger count = false :=
  ⟨checked load (by decide +kernel),by decide +kernel⟩

-- Distinguish a missing edge from failing a mandatory local obligation.
-- The graph-only closure test passes on each augmented list.
def rejected (v : SpockIR.Val) (reason : SourceSem.Failure) (why : Finite.Failure) : Bool :=
  let xs := v :: rows
  shape xs 4 && RowAdapter.aligned admission.header program xs &&
  Certificate273.closure loaded xs && !(CertifiedRun.cover loaded xs).isOk &&
  !Finite.accepts admission.core (.closure (index program xs)) &&
  decide (Finite.diagnose admission.core (bk program v) = some why) &&
  decide ((sourceState program v).bind (SourceSem.diagnoseAt graph call.model) =
    some (.ok (some reason))) &&
  decide ((sourceRows program xs).map (SourceSem.checkSafe graph call.model) = some false) &&
  !applyCheck xs 4

theorem localFailures :
    rejected (extra 2 false 0) .deadlock .deadlock = true ∧
    rejected (extra 3 true (-1)) (.predicateFalse 0) .generated = true ∧
    rejected (extra 2 true 1) (.predicateFalse 1) (.invariant 0 1 "Buffer" "conserved") = true ∧
    rejected (extra 0 true (-9223372036854775808)) .stepFault .stepFault = true := by
  decide +kernel

-- Keep field type IDs and values unchanged, exchange only the labels.
def crossed := {program with types := #[⟨"Buffer",.struct
  [⟨"room",2⟩,⟨"flush",0⟩,⟨"used",1⟩]⟩]}

-- The extra, unused bind leaves all cover expansions intact. The #608
-- check traverses every action. The live edit instead drains on every step.
def initAction := (program.actions[program.model.init]?).get (by decide +kernel)
def appended (body : SpockIR.Step) := {program with
  actions := program.actions.push
    ⟨"Buffer::unused",0,[⟨"tmp",stateTy program⟩],body⟩}
def nested := appended (.bind 0 program.model.init [] initAction.body)
def changed := {program with
  actions := program.actions.modify program.model.next fun act => {act with body := initAction.body}}

def inspect (p : SpockIR.Program) := do
  let ir ← (SpockIR.Ctx.load p).toOption
  guard (rows.all (vtB ir.prog (stateTy ir.prog)) && (CertifiedRun.cover ir rows).isOk)
  return (CertifiedRun.continuationFree ir.prog,RowAdapter.aligned admission.header ir.prog rows,
    Fuel.profile.test ir admission.core.model,check admission ir rows count)

theorem boundaries :
    inspect program = some (true,true,true,true) ∧
    inspect crossed = some (true,false,true,false) ∧
    inspect (appended initAction.body) = some (true,true,true,true) ∧
    inspect nested = some (false,true,false,false) ∧
    inspect changed = some (true,true,false,false) := by decide +kernel

#print axioms counts
#print axioms missing
#print axioms superset
#print axioms localFailures
#print axioms boundaries
end B1.V1.Scheduled.Cover.Controls

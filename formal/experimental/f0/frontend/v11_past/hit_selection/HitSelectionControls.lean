import HitSelection
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.HitSelection.Controls
open Surface

set_option Elab.async false
set_option maxRecDepth 65536

def pathExpr (a b : String) (s : Span) : Expr :=
  .mk (.path ⟨[⟨a, ⟨s.lo, s.lo + a.length⟩⟩, ⟨b, ⟨s.lo + a.length + 2, s.hi⟩⟩], s⟩) s

def ready := pathExpr "Meter" "ready" ⟨30, 42⟩
def full := pathExpr "Meter" "full" ⟨44, 55⟩
def again := pathExpr "Meter" "ready" ⟨57, 69⟩
def goals := [ready, full, again]
def seqValue : Expr := .mk (.seq goals) ⟨29, 70⟩
def assignment (e : Expr) : ModelEntry := .set ⟨"covers", ⟨20, 26⟩⟩ e ⟨20, 71⟩
def prior : ModelEntry := .const ⟨"N", ⟨10, 11⟩⟩ (.mk (.int 1) ⟨14, 15⟩) ⟨10, 16⟩
def localItem (es : List ModelEntry) : ModelItem := ⟨⟨"run", ⟨6, 9⟩⟩, none, es, ⟨0, 73⟩⟩
def source (e : Expr) : File := ⟨[.model (localItem [prior, assignment e])]⟩
def original := source seqValue

def firstGoal : Stage := ⟨"Meter", "ready", ⟨30, 42⟩, ⟨30, 42⟩⟩
def middle : Stage := ⟨"Meter", "full", ⟨44, 55⟩, ⟨44, 55⟩⟩
def lastGoal : Stage := ⟨"Meter", "ready", ⟨57, 69⟩, ⟨57, 69⟩⟩
def askStages (gs : List Stage) : Request := ⟨1, ⟨20, 71⟩, ⟨29, 70⟩, gs⟩
def ladder := askStages [firstGoal, middle, lastGoal]
def otherOwner := askStages (ladder.stages.map fun g => { g with owner := "Other" })
-- Exchange only the names. Stale source positions have independent controls.
def exchanged := askStages [{ firstGoal with method := "full" }, { middle with method := "ready" }, lastGoal]
def stale := askStages [firstGoal, middle, { lastGoal with span := firstGoal.span }]
def stalePath := askStages [firstGoal, { middle with pathSpan := firstGoal.pathSpan }, lastGoal]

def repeated (e : Expr) : File := ⟨[.model (localItem [prior, assignment seqValue, assignment e])]⟩
def absent : File :=
  ⟨[.model (localItem [prior, .set ⟨"invariants", default⟩ seqValue ⟨20, 71⟩])]⟩
def unordered := source (.mk (.set goals) ⟨29, 70⟩)
def emptyList := source (.mk (.seq []) ⟨29, 70⟩)
def bareRequest := { askStages [firstGoal] with listSpan := firstGoal.span }
def inherited : File :=
  ⟨[.model { localItem [prior, assignment seqValue] with base := some ⟨"base", default⟩ }]⟩
def twins : File := ⟨original.items ++ original.items⟩
def oneGoal (x : Expr) := source (.mk (.seq [x]) ⟨29, 70⟩)
def shortPath : Expr := .mk (.path ⟨[⟨"ready", default⟩], ⟨30, 42⟩⟩) ⟨30, 42⟩
def nested : Expr :=
  .mk (.path ⟨[⟨"X", default⟩, ⟨"Meter", default⟩, ⟨"ready", default⟩], ⟨30, 42⟩⟩) ⟨30, 42⟩
def blankOwner := oneGoal (pathExpr "" "ready" ⟨30, 42⟩)
def blankMethod := oneGoal (pathExpr "Meter" "" ⟨30, 42⟩)

theorem ordered :
    check original "run" ladder = .ok () ∧
    check (oneGoal ready) "run" (askStages [firstGoal]) = .ok () ∧
    check (oneGoal (pathExpr "Other" "ready" ⟨30, 42⟩)) "run"
      (askStages [{ firstGoal with owner := "Other" }]) = .ok () := by decide +kernel

-- General settings take the first match and accept additional container shapes.
theorem general_lookup :
    SourceSem.settingAt [prior, assignment seqValue, assignment ready] "covers" =
      some (1, seqValue, ⟨20, 71⟩) ∧
    listAt [assignment (.mk (.set goals) ⟨29, 70⟩)] "covers" = .ok goals ∧
    listAt [assignment ready] "covers" = .ok [ready] ∧
    listAt [prior] "covers" = .ok [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reject_owner :
    check original "run" otherOwner = .gap (.frame "history selection") := by decide +kernel
theorem reject_order :
    check original "run" exchanged = .gap (.frame "history selection") := by decide +kernel
theorem reject_span :
    check original "run" stale = .gap (.frame "history selection") := by decide +kernel
theorem reject_path :
    check original "run" stalePath = .gap (.frame "history selection") := by decide +kernel
theorem reject_entry :
    check original "run" { ladder with entrySpan := default } = .gap (.frame "history selection") := by decide +kernel
theorem reject_list :
    check original "run" { ladder with listSpan := default } = .gap (.frame "history selection") := by decide +kernel
theorem reject_position :
    check original "run" { ladder with position := 0 } = .gap (.frame "history selection") := by decide +kernel
theorem reject_drop :
    check original "run" (askStages [firstGoal, middle]) = .gap (.frame "history selection") := by decide +kernel
theorem reject_extra :
    check original "run" (askStages [firstGoal, middle, lastGoal, lastGoal]) = .gap (.frame "history selection") := by decide +kernel
theorem reject_duplicate :
    check (repeated seqValue) "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_shadow :
    check (repeated ready) "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_empty :
    check emptyList "run" (askStages []) = .gap (.frame "history selection") := by decide +kernel
theorem reject_absent :
    check absent "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_set :
    check unordered "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_bare :
    check (source ready) "run" bareRequest = .gap (.frame "history selection") := by decide +kernel
theorem reject_inherited :
    check inherited "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_models :
    check twins "run" ladder = .gap (.frame "history selection") := by decide +kernel
theorem reject_unqualified :
    check (oneGoal shortPath) "run" (askStages [firstGoal]) = .gap (.frame "history selection") := by decide +kernel
theorem reject_nested :
    check (oneGoal nested) "run" (askStages [firstGoal]) = .gap (.frame "history selection") := by decide +kernel
theorem reject_blank_owner :
    check blankOwner "run" (askStages [{ firstGoal with owner := "" }]) = .gap (.frame "history selection") := by decide +kernel
theorem reject_blank_method :
    check blankMethod "run" (askStages [{ firstGoal with method := "" }]) = .gap (.frame "history selection") := by decide +kernel

open Lean in
run_cmd do
  for root in [``matchesStage_sound, ``aligned_sound, ``bound_sound, ``check_sound,
      ``ordered, ``general_lookup,
      ``reject_owner, ``reject_order, ``reject_span, ``reject_path,
      ``reject_entry, ``reject_list, ``reject_position, ``reject_drop,
      ``reject_extra, ``reject_duplicate, ``reject_shadow, ``reject_empty,
      ``reject_absent, ``reject_set, ``reject_bare, ``reject_inherited,
      ``reject_models, ``reject_unqualified, ``reject_nested, ``reject_blank_owner,
      ``reject_blank_method] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HitSelection.Controls

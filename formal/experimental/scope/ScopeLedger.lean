import ScopeClassify

/-!
# The completeness ledger row of one input

The classifier runs first and alone. The translator's outcome is an input to the row,
never to the classification. An exclusion is exactly a first source refusal, whatever the
translator did. An in-scope input the translator fails is a completeness defect, and CI
fails on it. A translator that accepts an out-of-scope input does not change the row.
-/

namespace Scope
open Surface

inductive Row where
  | translated
  | defect
  | excluded (r : Refusal)

def Row.ofOutcome : Outcome → Bool → Row
  | .refused r, _ => .excluded r
  | .inScope _, true => .translated
  | .inScope _, false => .defect

def Row.fails : Row → Bool
  | .defect => true
  | _ => false

/-- A translator as the ledger sees it: whether it certified the selection. This lane
runs none. Every theorem below holds for every translator, so none depends on what a
translator does; the controls name the stub they supply. -/
abbrev Translator := Graph → Invocation → Bool

def row (tr : Translator) (lim : Limits) (g : Graph) (call : Invocation) : Row :=
  Row.ofOutcome (classifyInput lim g call) (tr g call)

/-- Failure to translate cannot establish an exclusion: for every translator, the
exclusion is exactly the first source refusal. -/
theorem row_excluded {lim g call r} (tr : Translator) :
    row tr lim g call = .excluded r ↔ SourceFirst lim g call r := by
  rw [← classify_refused]
  unfold row
  cases classifyInput lim g call <;> cases tr g call <;> simp [Row.ofOutcome]

/-- For every translator, a defect is exactly an in-scope input it does not certify. -/
theorem row_defect {lim g call} (tr : Translator) :
    row tr lim g call = .defect ↔ InScope lim g call ∧ tr g call = false := by
  rw [← classify_inScope]
  unfold row
  cases classifyInput lim g call <;> cases tr g call <;> simp [Row.ofOutcome]

/-- Control: an always-refusing translator makes every in-scope input a defect. -/
theorem always_refusing {lim g call} (h : InScope lim g call) :
    (row (fun _ _ => false) lim g call).fails := by
  have := (row_defect (fun _ _ => false)).mpr ⟨h, rfl⟩
  rw [this]
  rfl

/-- Control: a classifier that refuses an in-scope input names no first source refusal. -/
theorem refuse_everything {lim g call} (h : InScope lim g call) (r : Refusal) :
    ¬ SourceFirst lim g call r :=
  scope_disjoint h

end Scope

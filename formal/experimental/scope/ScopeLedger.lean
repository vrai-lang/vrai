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

def row (lim : Limits) (g : Graph) (call : Invocation) (translated : Bool) : Row :=
  Row.ofOutcome (classifyInput lim g call) translated

/-- Failure to translate cannot establish an exclusion: the exclusion is the first source
refusal for every translator outcome. -/
theorem row_excluded {lim g call r} (t : Bool) :
    row lim g call t = .excluded r ↔ SourceFirst lim g call r := by
  rw [← classify_refused]
  unfold row
  cases classifyInput lim g call <;> cases t <;> simp [Row.ofOutcome]

theorem row_defect {lim g call} (t : Bool) :
    row lim g call t = .defect ↔ InScope lim g call ∧ t = false := by
  rw [← classify_inScope]
  unfold row
  cases classifyInput lim g call <;> cases t <;> simp [Row.ofOutcome]

/-- Control: an always-refusing translator makes every in-scope input a defect. -/
theorem always_refusing {lim g call} (h : InScope lim g call) : (row lim g call false).fails := by
  have := (row_defect false).mpr ⟨h, rfl⟩
  rw [this]
  rfl

/-- Control: a classifier that refuses an in-scope input names no first source refusal. -/
theorem refuse_everything {lim g call} (h : InScope lim g call) (r : Refusal) :
    ¬ SourceFirst lim g call r :=
  scope_disjoint h

end Scope

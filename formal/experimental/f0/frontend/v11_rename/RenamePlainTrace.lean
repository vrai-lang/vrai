import RenameTrace

/-!
# Replay failures with no constraints

Keep the original unfiltered reader and its complete list of factors.
The same replay as for a constrained witness checks every permutation,
including intermediate steps. A successful replay says nothing about
the symmetry of paths outside this family of traces.
-/

namespace F0.V11.Rename
open SourceSem (Failure)

def PlainTrace (g : Surface.Graph) (m : String) (names : List Grouping)
    (scope : F0.Canonical.Coverage) (tr : List V) (f : Failure) : Prop :=
  ViolationC g m scope tr f ∧ Supplement g m names ∧
    ∃ c fs, BoundC g m scope c ∧ c.constraints = [] ∧
      read g m = .ok (c.base, fs) ∧ fs.map Prod.fst = names ∧
      c.Violation tr f ∧ ∀ vs, TraceImage fs tr vs → c.Violation vs f

theorem replayPlain {g m names c fs scope tr f}
    (ok : Supplement g m names) (bound : BoundC g m scope c)
    (setting : read g m = .ok (c.base, fs)) (labels : fs.map Prod.fst = names)
    (h : allFail c fs tr f = true) : PlainTrace g m names scope tr f := by
  have both := failed h
  refine ⟨⟨c, bound, both.1⟩, ok, c, fs, bound, ?_, setting, labels, both⟩
  simp only [read, bound.1] at setting
  split at setting <;> first | assumption | contradiction

open Lean Elab Term

elab "plainFactors% " path:str model:str : term => do
  match read (← graphFile path.getString) model.getString with
  | .ok (_, fs) => return toExpr fs
  | .error e => throwError "{e}"

end F0.V11.Rename

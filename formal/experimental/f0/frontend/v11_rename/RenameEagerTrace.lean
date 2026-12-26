import RenamePlainTrace
import RenameEager

/-!
# Recheck the loaded failure with whole quantifiers

The start set is the one from readC. Keep the filters and their indices,
changing the evaluation of the program that contains them. The same list
of candidates and the same failure must work for both evaluations.
-/

namespace F0.V11.Rename.Eager
open SourceSem (Failure)

def traceContext (c : Context) : Context := { c with base := program c.base }

def Replay (g : Surface.Graph) (m : String) (names : List Grouping)
    (scope : F0.Canonical.Coverage) (tr : List V) (f : Failure) : Prop :=
  ∃ c fs, BoundC g m scope c ∧
    (readFiltered g m = .ok (c, fs) ∨ read g m = .ok (c.base, fs)) ∧
    fs.map Prod.fst = names ∧
    (traceContext c).Violation tr f ∧
    ∀ vs, TraceImage fs tr vs → (traceContext c).Violation vs f

theorem replay {g m names scope c fs tr f}
    (bound : BoundC g m scope c)
    (setting : readFiltered g m = .ok (c, fs) ∨ read g m = .ok (c.base, fs))
    (labels : fs.map Prod.fst = names)
    (h : allFail (traceContext c) fs tr f = true) : Replay g m names scope tr f :=
  ⟨c, fs, bound, setting, labels, failed h⟩

end F0.V11.Rename.Eager

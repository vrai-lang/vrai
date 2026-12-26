import RenameSource
import V11OrbitRefuse

/-!
# Negative control for the transition law

Failure to derive a rule need not mean the symmetry is wrong. Here we can
also *disprove* it when the two sides disagree already at a start.
-/

namespace F0.V11.Rename

def disagrees (g : Surface.Graph) (m : String) : Bool :=
  match read g m with
  | .error _ => false
  | .ok (q, fs) => fs.any fun a => q.starts.any fun v =>
    (perms a.2.1).any fun σ => uneven a.2.1 q a.2.2 [v] σ

theorem counterexample {g m} (h : disagrees g m = true) :
    ∃ q fs, read g m = .ok (q, fs) ∧ ¬ Laws q fs := by
  unfold disagrees at h
  split at h
  · cases h
  · rename_i q fs e
    obtain ⟨a, ma, v⟩ := List.any_eq_true.mp h
    obtain ⟨x, _, bad⟩ := List.any_eq_true.mp v
    obtain ⟨σ, _, bad⟩ := List.any_eq_true.mp bad
    exact ⟨q, fs, e, fun laws => not_symmetric bad (laws a ma)⟩

end F0.V11.Rename

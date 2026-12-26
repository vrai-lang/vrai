import RenameFiltered
import V11ConstrainCert

namespace F0.V11.Rename

/-- Look one step from an admitted start, including successors that
are rejected by the search. This is a sufficient test for asymmetry. -/
def differentBoundary (g : Surface.Graph) (m : String) : Bool :=
  match readFiltered g m with
  | .error _ => false
  | .ok (c, fs) => fs.any fun a => c.base.starts.any fun v =>
    admitted c none v && (perms a.2.1).any fun σ =>
      let f := a.2.2.ren (act σ)
      (c.base.edges v).any fun w =>
        admitted c (some v) w != admitted c (some (f v)) (f w)

theorem boundaryCounter {g m} (h : differentBoundary g m = true) :
    ∃ c fs, readFiltered g m = .ok (c, fs) ∧ ¬ (∀ a ∈ fs, FilterLaw c a.2.1 a.2.2) := by
  unfold differentBoundary at h
  split at h
  · cases h
  · rename_i c fs e
    obtain ⟨a, ma, start⟩ := List.any_eq_true.mp h
    obtain ⟨v, mv, test⟩ := List.any_eq_true.mp start
    simp only [Bool.and_eq_true] at test
    obtain ⟨yes, bad⟩ := test
    obtain ⟨σ, perm, bad⟩ := List.any_eq_true.mp bad
    obtain ⟨w, mw, ne⟩ := List.any_eq_true.mp bad
    refine ⟨c, fs, e, fun laws => ?_⟩
    have steps := (laws a ma).next σ (mem_perms.mp perm) v (.start mv (admitted_iff.mp yes))
    obtain ⟨_, _, ⟨_, rfl⟩, eq⟩ := steps.left w mw
    simp only [admitted, eq, bne_self_eq_false] at ne
    cases ne

end F0.V11.Rename

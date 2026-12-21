import F0Input
import F0Induction

namespace F0
open SourceSem

def bounds (v : Val) : Prop :=
  ∃ x : Int, v = row x ∧ 0 ≤ x ∧ x ≤ 2 ∧ x ≠ 1

-- Handwritten case split on the scalar predicates. No search or finite
-- closure theorem in this import graph.
theorem bounded_safe (g : Surface.Graph) (ok : (loaded g).isSome)
    (init : ((loaded g).get ok).val.2 = [row 0])
    (up : successors ((loaded g).get ok).val.1 (row 0) = [row 2])
    (down : successors ((loaded g).get ok).val.1 (row 2) = [row 0])
    (zero : diagnose ((loaded g).get ok).val.1 (row 0) = .ok none)
    (two : diagnose ((loaded g).get ok).val.1 (row 2) = .ok none) :
    Safe g "probe" := by
  have phases (v) (hv : bounds v) : v = row 0 ∨ v = row 2 := by
    obtain ⟨x, rfl, lo, hi, skip⟩ := hv
    rcases (show x = 0 ∨ x = 2 by omega) with rfl | rfl <;> simp
  have a : bounds (row 0) := ⟨0, rfl, by decide, by decide, by decide⟩
  have b : bounds (row 2) := ⟨2, rfl, by decide, by decide, by decide⟩
  apply safe ((loaded g).get ok).property bounds
  · simpa only [init, List.mem_singleton, forall_eq] using a
  · intro v hv w hw
    rcases phases v hv with rfl | rfl
    · simp only [Follows, up, List.mem_singleton] at hw
      exact hw.symm ▸ b
    · simp only [Follows, down, List.mem_singleton] at hw
      exact hw.symm ▸ a
  · intro v hv
    rcases phases v hv with rfl | rfl
    · exact zero
    · exact two

set_option Elab.async false
set_option maxRecDepth 8192

#time theorem direct_safe : Safe (graph .direct) "probe" := by
  apply bounded_safe _ (by decide +kernel) <;> decide +kernel

#time theorem methods_safe : Safe (graph .methods) "probe" := by
  apply bounded_safe _ (by decide +kernel) <;> decide +kernel

#print axioms direct_safe
#print axioms methods_safe
end F0

import ReadBackSimulation
import ReadBackIndependent

namespace SourceSem.EffectLink
open SourceSem SourceSem.Fixtures

theorem boxClosed_true : boxClosed = true := by decide +kernel

def tailCorresponds : Bool := corresponds writeRead "tail"

/-- Split only verification of conjunctions. No worlds are discarded. -/
private theorem halves {α} {xs : List α} {f : α → Bool}
    (l : (xs.take (xs.length / 2)).all f = true)
    (r : (xs.drop (xs.length / 2)).all f = true) : xs.all f = true := by
  have h := List.all_append (xs := xs.take (xs.length / 2)) (ys := xs.drop (xs.length / 2)) (f := f)
  rw [List.take_append_drop,l,r] at h
  exact h

private def loadWitness :
    Option {v : Ctx × List Val // load writeRead "tail" = .ready v.1 v.2} :=
  match load writeRead "tail" with
  | .ready ctx starts => some ⟨(ctx,starts),rfl⟩
  | _ => none

private def selected := loadWitness.get (by decide +kernel)

theorem tailCorresponds_true : tailCorresponds = true := by
  rw [tailCorresponds,corresponds,selected.property]
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  apply halves <;> apply halves <;> decide +kernel

theorem tail_source_safe : Safe writeRead "tail" :=
  transfer tailCorresponds_true boxClosed_true

end SourceSem.EffectLink

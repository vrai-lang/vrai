import EffectFrontiers

namespace SourceSem.Chunks.Rust.Controls
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The last singleton block is the only missing state. Witness a
    transition into it from the last row in the preceding block. -/
def lostEdge (g : Surface.Graph) (ys : List Val) : Bool :=
  let short := ys.take 624
  match load g "m", short[623]?, ys[624]? with
  | .ready ctx _, some v, some w =>
    startsIn g "m" short && decide (w ∈ successors ctx v) && decide (w ∉ short) &&
    indexedAt index g "m" ys v && !indexedAt index g "m" short v &&
    !checkAt g "m" short v
  | _, _, _ => false

theorem incomplete {g ys} (lost : lostEdge g ys = true) :
    checkSafe g "m" (ys.take 624) ≠ true := by
  intro valid
  simp only [check_eq, Bool.and_eq_true, remaining, List.drop_zero, List.all_eq_true] at valid
  unfold lostEdge at lost
  dsimp only at lost
  split at lost
  · rename_i _ v _ _ hv _
    simp only [Bool.and_eq_true] at lost
    have bad := lost.2
    rw [valid.2 v (List.mem_of_getElem? hv)] at bad
    contradiction
  · contradiction

theorem lostSuccessors :
    checkSafe twoCounters "m" (twoRows.take 624) ≠ true ∧
    checkSafe initOrder "m" (orderRows.take 624) ≠ true :=
  ⟨incomplete (by decide +kernel), incomplete (by decide +kernel)⟩

#print axioms lostSuccessors
run_cmd audit ``lostSuccessors
end SourceSem.Chunks.Rust.Controls

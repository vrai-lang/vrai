import ChunkSplit

/- Keep all starts and omit just row 8. A retained state in the first
   block has that exact successor in the next block. -/
namespace SourceSem.Chunks.Pilot
open Fixtures
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def damaged := cover.eraseIdx 8

def lostEdge : Bool :=
  match load countersPilot "good", cover[1]?, cover[8]? with
  | .ready ctx _, some v, some w =>
      decide (v ∈ damaged.take 8) && decide (w ∈ successors ctx v) && decide (w ∉ damaged)
  | _, _, _ => false

theorem omission :
    damaged.length = 69 ∧
    startsIn countersPilot "good" damaged = true ∧ lostEdge = true ∧
    block countersPilot "good" damaged 0 8 = false ∧
    checkSafe countersPilot "good" damaged = false := by
  have bad : block countersPilot "good" damaged 0 8 = false := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, bad, ?_⟩
  rw [check_eq, parts _ _ _ 0 8, bad, Bool.false_and, Bool.and_false]

#print axioms omission
run_cmd audit ``omission
end SourceSem.Chunks.Pilot

import SemCheck
import MapDischarge
import FieldBoundary

namespace TupleProof.FiniteMap.Pilot
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

def graph : Surface.Graph := fixture% "tcommit.json"

#time theorem safe : Safe graph "three_rms" := by prove_tuple

private def ctx := ((F0.loaded graph "three_rms").get (by decide +kernel)).val.1
private def p := (readMap graph "three_rms").get (by decide +kernel)

-- Count the actual obligations consumed by Arm.check after filtering.
def obligations (q : Plan) :=
  q.shape.indices.flatMap fun i => q.calls.flatMap fun f =>
    f.arms.flatMap fun a => (q.shape.affected i).map fun ij => (i,a.after,ij)

theorem coverage :
    p.starts = [[0,0,0]] ∧ p.shape.pairs.length = 9 ∧
    p.shape.indices.map (fun i => (p.shape.affected i).length) = [5,5,5] ∧
    (p.calls.flatMap Call.arms).length = 3 ∧ (obligations p).length = 45 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Remove the second nested alternative while retaining all keys and guards.
private def omitted : Plan :=
  { p with calls := p.calls.map fun
      | .many as => .many (as.take 1)
      | x => x }

#time theorem omitted_alternative : omitted.check = true ∧ ¬ omitted.source ctx := by
  refine ⟨rfl,?_⟩
  intro h
  have bad : step ctx (omitted.shape.row [0,0,0]) ≠ omitted.run ctx [0,0,0] := by decide +kernel
  exact bad (All.use h (xs := [0,0,0]) rfl).2

private def weak : Surface.Graph := fixture% "weak.json"
private def changed := (readMap weak "three_rms").get (by decide +kernel)
private def changedCtx := ((F0.loaded weak "three_rms").get (by decide +kernel)).val.1

-- Final state first. Prepare three managers, commit one, abort another.
private def trace : List Val :=
  [[2,3,1],[2,1,1],[1,1,1],[1,1,0],[1,0,0],[0,0,0]].map p.shape.row

#time theorem weakened_guard :
    changed.source changedCtx ∧ changed.check = false ∧
    Violation weak "three_rms" trace (.predicateFalse 0) ∧
    checkViolation graph "three_rms" trace (.predicateFalse 0) = false := by
  refine ⟨?_,rfl,checkViolation_sound (by decide +kernel),by decide +kernel⟩
  map_source

end TupleProof.FiniteMap.Pilot

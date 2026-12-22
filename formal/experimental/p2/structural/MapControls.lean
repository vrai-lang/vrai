import MapCorrespondence

namespace F0029.MapRows.Controls
open RustSearch Quantified SourceSem
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

/-- Keep the arity and the valid scalar components, repeat one key. -/
def corrupt : SpockIR.Val → SpockIR.Val
  | .struct d [.map ((k,v) :: (_,w) :: rest)] =>
      .struct d [.map ((k,v) :: (k,w) :: rest)]
  | x => x

def broken := rows.modify 0 (fun r => (corrupt r.1, r.2))

theorem corruptMap : shape pkt broken = false := by kernel_rfl

/-- Remove only the second enabled yield of the same call and key.
    Keep the cover and every other successor intact. -/
def dropPair : List Emission → List Emission
  | a :: b :: es =>
    if a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 != b.2.2.1 then a :: es
    else a :: dropPair (b :: es)
  | es => es

def missing := rows.map fun r => (r.1, dropPair r.2)

def count (r : Run) : Nat :=
  match r with
  | .done vs _ => vs.length
  | .gap _ => 0

def counts (p : Packet) (rs : List Row) : Bool :=
  match load p.graph p.id.model with
  | .ready ctx _ =>
    (rs.map (fun r => (sourceState p.program r.1).map (step ctx))).map (Option.map count) ==
    (rs.map (fun r => (sourceRows p.program (targets r)).map
      (fun vs => Run.done vs false))).map (Option.map count)
  | _ => false

theorem count_agrees {p rs} (h : Ordered p rs) : counts p rs = true := by
  unfold Ordered at h
  split at h
  · rename_i _ _ _ loaded _
    unfold counts
    rw [loaded]
    simp [h.2.1]
  · contradiction

theorem droppedAlternative :
    missing.map Prod.fst = cover ∧ shape pkt missing = true ∧
    (missing.map (fun r => r.2.length)).sum + 1 = (rows.map (fun r => r.2.length)).sum ∧
    ¬ Ordered pkt missing := by
  refine ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, fun h => ?_⟩
  have fail : counts pkt missing = false := by kernel_rfl
  rw [count_agrees h] at fail
  contradiction

#print axioms corruptMap
#print axioms droppedAlternative
end F0029.MapRows.Controls

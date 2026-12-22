import MapRows

namespace F0029.MapRows
open RustSearch SourceSem Quantified

/-- A finite graph test on projected values. No call to the source step evaluator. -/
def closed (p : SpockIR.Program) (rs : List Row) (ss : List Val) : Bool :=
  rs.all fun r => (sourceRows p (targets r)).any fun ws =>
    (dedup ws).all fun w => decide (w ∈ ss)

theorem positions {p : SpockIR.Program} {rs : List Row} {ss : List Val}
    (h : sourceRows p (rs.map Prod.fst) = some ss) :
    rs.map (fun r => sourceState p r.1) = ss.map some := by
  induction rs generalizing ss with
  | nil => simp [sourceRows] at h; simp [← h]
  | cons r rs ih =>
    cases hv : sourceState p r.1 <;> cases ht : sourceRows p (rs.map Prod.fst) <;>
      simp [sourceRows,hv,ht] at h
    subst ss
    simp [hv,ih ht]

/-- The source proof consumes the ordered correspondence. Only after
    establishing raw step equality may closure discard duplicates. -/
theorem structural {p : Packet} {rs : List Row} {ss : List Val}
    (projection : sourceRows p.program (rs.map Prod.fst) = some ss)
    (order : Ordered p rs)
    (policy : ∀ ctx starts, load p.graph p.id.model = .ready ctx starts →
      ctx.frame.deadlock.enabled = false)
    (closure : closed p.program rs ss = true) :
    checkSafe p.graph p.id.model ss = true := by
  have pos := positions projection
  unfold Ordered at order
  unfold checkSafe
  split at order
  · rename_i ctx v first loaded head
    rw [loaded]
    obtain ⟨init,steps,tests⟩ := order
    have start : v ∈ ss := by
      have mem : some v ∈ ss.map some := by
        rw [← pos]
        exact List.mem_map.mpr ⟨first,List.mem_of_mem_head? head,init⟩
      simpa using mem
    simp only [closedSafe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨by simpa using start, ?_⟩
    intro s member
    have m : some s ∈ rs.map (fun r => sourceState p.program r.1) := by
      rw [pos]
      exact List.mem_map_of_mem member
    obtain ⟨r,hr,hs⟩ := List.mem_map.mp m
    have stepAt := List.map_inj_left.mp steps r hr
    have predAt := List.map_inj_left.mp tests r hr
    unfold closed at closure
    have inside := List.all_eq_true.mp closure r hr
    cases h : sourceRows p.program (targets r) with
    | none => simp [h] at inside
    | some ws =>
      simp [hs,h] at stepAt predAt
      constructor
      · simpa [successors,stepAt,h,List.all_eq_true] using inside
      · unfold diagnose
        rw [stepAt,predAt]
        simp [isGap,firstIndex,policy ctx _ loaded]
  · contradiction

end F0029.MapRows

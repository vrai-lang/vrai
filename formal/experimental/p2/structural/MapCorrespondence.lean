import MapInput
namespace F0029.MapRows
open RustSearch Quantified SourceSem
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option pp.maxSteps 120

abbrev rows := sample.rows
def cover := rows.map Prod.fst
def states := (sourceRows pkt.program cover).getD []

theorem schema : shape pkt rows = true := by kernel_rfl
theorem projected : sourceRows pkt.program cover = some states := by kernel_rfl
theorem emitted : rows.all (fun r => (sourceRows pkt.program (targets r)).isSome) = true :=
  by kernel_rfl

theorem ordered : Ordered pkt rows := by
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem original : Executed sample.src rows := by
  exact ⟨by kernel_rfl, by kernel_rfl, source_rows, by kernel_rfl⟩

theorem executed : Executed pkt.program rows := by
  have same : pkt.program = sample.dst := by kernel_rfl
  rw [same]
  exact ⟨by kernel_rfl, by kernel_rfl, expanded_rows, by kernel_rfl⟩

#print axioms ordered
#print axioms executed
end F0029.MapRows

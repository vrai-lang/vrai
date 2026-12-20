import ChunkPlan
import SemQuote

/- The exporter supplies an untrusted graph. Freeze it and its proposed
   cover once, identically for the whole and the split proof. -/
namespace SourceSem.Chunks.Scale
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def model : Surface.Graph := by_elab quoteGraph (← IO.FS.readFile "scaled.json")
def cover : List Val := by_elab return Lean.toExpr (reach model "good" 1024)

theorem count : cover.length = 168 ∧ cover.Nodup := by decide +kernel

#print axioms count
run_cmd audit ``count
#eval (model.entry, cover.length, edges model "good" cover)
end SourceSem.Chunks.Scale

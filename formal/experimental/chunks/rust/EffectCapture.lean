import CaptureIRQuote
import EffectLayout
import EffectGraphs
import ChunkPlan

/- The IR parser is used for quotation only. The kernel sees the whole
   decoded program and the ordered, tagged values (including all ids). -/
namespace SourceSem.Chunks.Rust
open Lean (Json)
open Fixtures

structure Capture where
  program : SpockIR.Program
  rows : List SpockIR.Val
  deriving Lean.ToExpr

private def decode (j : Json) : Except String Capture := do
  let program ← SpockIR.decodeProgram (← j.getObjVal? "program")
  let raw : List Json ← j.getObjValAs? _ "cover"
  let rows ← raw.mapM fun v => do
    let x ← SpockIR.decodeVal v
    unless SpockIR.encodeVal x == v do throw "lossy tagged value"
    return x
  return ⟨program, rows⟩

elab "effectCapture% " file:str : term => do
  let raw ← IO.FS.readFile file.getString
  return Lean.toExpr (← IO.ofExcept (Json.parse raw >>= decode))

deriving instance Lean.ToExpr for Bounds
deriving instance Lean.ToExpr for Handler
deriving instance Lean.ToExpr for Slot
deriving instance Lean.ToExpr for Layout

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def two : Capture := effectCapture% "two_counters.json"
def order : Capture := effectCapture% "init_order.json"

/-- Both inputs must independently establish this layout. -/
def shared : Layout := by_elab
  let some l := layout twoCounters "m" two.program | throwError "layout refused"
  return Lean.toExpr l

theorem two_layout : layout twoCounters "m" two.program = some shared := by decide +kernel
theorem order_layout : layout initOrder "m" order.program = some shared := by decide +kernel

#print axioms two_layout
#print axioms order_layout
run_cmd audit ``two_layout
run_cmd audit ``order_layout
end SourceSem.Chunks.Rust

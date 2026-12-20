import EffectCapture
import EffectRows
import EffectPlan
import CaptureIREq

namespace SourceSem.Chunks.Rust
open Fixtures Effects
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

/- Untrusted proposal, checked below against each stream separately.
   Sort only to assign an index to each value. Leave the cover untouched. -/
def quoteRows (c : Capture) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some ys := c.rows.mapM (project shared) | throwError "invalid Rust row"
  return Lean.toExpr ys

def twoRows : List Val := by_elab quoteRows two
def orderRows : List Val := by_elab quoteRows order

def lookup : List Nat := by_elab
  let index := twoRows.zipIdx.mergeSort fun x y => decide (position x.1 ≤ position y.1)
  return Lean.toExpr (index.map Prod.snd)

def index (v : Val) : Nat := lookup[position v]?.getD lookup.length

theorem two_count : twoRows.length = 625 ∧ twoRows.Nodup :=
  dense index (by decide +kernel)
theorem order_count : orderRows.length = 625 ∧ orderRows.Nodup :=
  dense index (by decide +kernel)

theorem two_start : irStarts two.program = some (two.rows.take 1) := by decide +kernel
theorem order_start : irStarts order.program = some (order.rows.take 1) := by decide +kernel

theorem two_paired : SameRows shared two.rows twoRows :=
  aligned (by decide +kernel)
theorem order_paired : SameRows shared order.rows orderRows :=
  aligned (by decide +kernel)

theorem two_agree : Agreement twoCounters "m" two.program two.rows twoRows 625 :=
  ⟨⟨_, two_layout, two_paired⟩, two_count.1, by decide +kernel, two_count.2, two_start,
    by decide +kernel⟩
theorem order_agree : Agreement initOrder "m" order.program order.rows orderRows 625 :=
  ⟨⟨_, order_layout, order_paired⟩, order_count.1, by decide +kernel, order_count.2, order_start,
    by decide +kernel⟩

#print axioms two_agree
#print axioms order_agree
run_cmd audit ``two_agree
run_cmd audit ``order_agree
run_cmd audit ``Agreement.raw
run_cmd audit ``Agreement.compared
end SourceSem.Chunks.Rust

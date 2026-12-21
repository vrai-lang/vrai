import RowCount
import Positions

namespace F0029.Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- Propose positions from the driver's packet. Check them on the exact
-- ordered rows bound to it by joined, without decoding another file.
elab "packetPositions%" : term => do
  let rows := RustSearch.Kernel.rawRows RustSearch.Kernel.capture.1.answer
  return Lean.toExpr (Positions.plan rows)

noncomputable def positions : Positions.Index := packetPositions%

theorem distinct : d.rows.Nodup :=
  Positions.nodup (Positions.lookup positions) (by decide +kernel)

theorem shape : d.rows ≠ [] ∧ d.rows.Nodup ∧ d.rows.length = packet.distinct :=
  ⟨nonempty, distinct, counted⟩

#print axioms distinct
#print axioms shape
end F0029.Indexed.Sample

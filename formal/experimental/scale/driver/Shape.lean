import Attach

namespace F0029.Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem shape : d.rows ≠ [] ∧ d.rows.Nodup ∧ d.rows.length = packet.distinct :=
  by decide +kernel

#print axioms shape
end F0029.Indexed.Sample

import MapEstablished

namespace F0029.RustSearch
elab "rustCapture%" : term => do Lean.Elab.Term.elabTerm (← `(mapInput%)) none
scoped notation "packetContract%" => MapRows.Structural
namespace Kernel
abbrev proposedPacket := MapRows.proposed
theorem established : MapRows.Structural proposedPacket.1 proposedPacket.2 :=
  MapRows.established
end Kernel
end F0029.RustSearch

import F0Input
import SourceAdapters
import Witness

namespace Job
open SourceDraft Frontend.Finite
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- Full-scope benchmark, with no pending requests. The trace (if any)
-- remains part of the conclusion, unlike a Boolean failure status.
#time theorem verified : Claim subject model .Full [] [] (outcome witness) := by
  let c := (F0.Canonical.read subject model).toOption.get (by decide +kernel)
  have bound : F0.Canonical.Bound subject model .full c := ⟨rfl,by decide +kernel⟩
  exact fromCanonical bound (by decide +kernel) rfl (fun _ => ⟨bound.2,rfl,rfl⟩)
    (List.cons_ne_nil _ _) rfl (checkedGraph (w := witness) (by decide +kernel))
end Job

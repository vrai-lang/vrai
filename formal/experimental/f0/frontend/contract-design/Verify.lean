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
  let p := (F0.Loading.prepare subject model).toOption.get (by decide +kernel)
  let d := (SemSystemV2.lower p.view.graph model).get (by decide +kernel)
  let init := (F0.loaded d model).get (by decide +kernel)
  refine fromGraph (g := subject) (m := model) (p := p) (d := d) (c := init.val.1) (xs := init.val.2) (scope := .Full) (pending := []) (out := outcome witness) rfl rfl (by decide +kernel) rfl (fun _ => ⟨rfl,rfl⟩)
    rfl init.property ?_ rfl ?_
  · exact List.cons_ne_nil _ _
  · exact checkedGraph (g := subject) (m := model) (w := witness) (p := p.view) rfl (by decide +kernel)
end Job

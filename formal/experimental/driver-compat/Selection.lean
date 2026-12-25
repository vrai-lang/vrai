import Boundary
import B0V1Route

namespace Pillar
open F0029.B0 F0029.B0.V1

/-- Only a witnessed first exclusion AND a successful recording decision
    can authorize the recording probe. Limit errors never produce a ticket. -/
inductive Selected (g : Surface.Graph) (m : String) : Issuer → Prop where
  | source : Eligible installed g m → Selected g m .source
  | recording (r : Reason) : FirstExclusion installed g m r →
      route g m = .ok .recording → Selected g m .recording

def select (g : Surface.Graph) (m : String) :
    Except String {i : Issuer // Selected g m i} :=
  match h : classify installed g m with
  | .ok q => .ok ⟨.source, .source ⟨q, classify_ok.mp h⟩⟩
  | .excluded r =>
    match hr : route g m with
    | .ok .recording => .ok ⟨.recording, .recording r (classify_excluded.mp h) hr⟩
    | .ok .source => .error "contradictory classification"
    | .error e => .error e

end Pillar

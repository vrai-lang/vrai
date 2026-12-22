import Selection
import RustSearch

namespace Pillar
open F0029.B0.V1
open Lean (Json toJson)

run_cmd do
  let p ← IO.ofExcept (readPacket .recording (← readInput))
  let s ← IO.ofExcept (select p.graph p.id.model)
  unless decide (s.val = .recording ∧ recording = Issuer.recording.tag) do
    throwError "missing grammar exclusion"
  let r ← IO.ofExcept (F0029.RustSearch.check p)
  let result := match r.val with
    | .closure n => Json.mkObj [("kind", .str "closure"), ("entries", toJson n)]
    | .invariant name i slot n => Json.mkObj [("kind", .str "invariant"),
        ("name", .str name), ("occurrence", toJson i), ("slot", toJson slot),
        ("traceStates", toJson n)]
  proposal .recording p result

end Pillar

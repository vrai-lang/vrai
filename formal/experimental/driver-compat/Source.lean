import Selection
import B0V1Packet
import B0V1Plain

namespace Pillar
open F0029.B0.V1
open Lean (Json toJson)

run_cmd do
  let p ← IO.ofExcept (readPacket .source (← readInput))
  let s ← IO.ofExcept (select p.graph p.id.model)
  unless decide (s.val = .source ∧ contract = Issuer.source.tag) do throwError "source route differs"
  unless plainB p.graph p.id.model do throwError "ordinary checker rejected"
  let r ← IO.ofExcept (components p)
  let result := match r.val with
    | .closure n => Json.mkObj [("kind", .str "closure"), ("entries", toJson n)]
    | .invariant name i slot n => Json.mkObj [("kind", .str "invariant"),
        ("name", .str name), ("occurrence", toJson i), ("slot", toJson slot),
        ("traceStates", toJson n)]
  proposal .source p result

end Pillar

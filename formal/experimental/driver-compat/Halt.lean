import Boundary
import RustSearch

namespace Pillar
open Lean (Json toJson)

run_cmd do
  let p ← IO.ofExcept (readPacket .blocked (← readInput))
  let r ← IO.ofExcept (F0029.RustSearch.check p)
  let .deadlock n := r.val | throwError "expected mandatory deadlock"
  proposal .blocked p (Json.mkObj [("kind", .str "deadlock"), ("traceStates", toJson n)])

end Pillar

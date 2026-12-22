import F0Graph
import SemSystem

namespace F0
open SourceSem

def row (x : Int) : Val := .record "State" ["x"] (.cons (.int x) .nil)

-- Keep the successful load equation with the actual context. No synthetic
-- context or alternative model reader is used to discharge the premises.
def loaded (g : Surface.Graph) :
    Option { p : Ctx × List Val // load g "probe" = .ready p.1 p.2 } :=
  match load g "probe" with
  | .ready ctx starts => some ⟨(ctx, starts), rfl⟩
  | _ => none

end F0

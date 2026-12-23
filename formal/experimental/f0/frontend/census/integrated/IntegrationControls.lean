import Integrated
import SemQuote

namespace Frontend.Integrated
open SourceSem Surface
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

elab "fixture%" : term => do SourceSem.quoteGraph (← IO.FS.readFile "consumer.json")
private def fixture : Graph := fixture%

private def check (m : String) : String :=
  match read fixture m with
  | .error why => why
  | .ok p =>
    let ks := p.metadata.excluded.filterMap fun
      | (.set k _ _,_) => some k.text
      | _ => none
    match load p.graph m with
    | .ready _ [.record _ ["x"] (.cons (.int 4) .nil)] => String.intercalate "," ks
    | _ => "load failed"

-- Runtime regressions only. The imported path uses String.splitOn and
-- String.contains, which stock 4.37 cannot close by kernel reduction.
#guard check "child" == "fairness,properties"
#guard check "grandchild" == "restricted: constraints"
end Frontend.Integrated

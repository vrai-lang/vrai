import Verify
import SpecRankStatementV11
open F0.V11 F0.V11.Sym
namespace Job
set_option maxHeartbeats 0
set_option maxRecDepth 65536

example : Sym.RankedMap.links context hint ranked fair.judged [] = false := kernel_rfl%
example : (WithinRank.read subject model).map (·.all.length) = some 1 := kernel_rfl%

-- Compare with a direct reduction on this small graph. The quoted
-- placeholder must be replaced by the actual, nonempty initial states.
example : fair.base.steps.context.base.starts.isEmpty = false := kernel_rfl%
example : WithinRank.read subject model = some fair := kernel_rfl%

-- Even if the source map and level still load, neither a dropped map nor a
-- vacuous goal list may produce a full inventory.
def dropped : FairContext := { fair with all := [] }
def vacant : FairContext := { fair with judged := fair.judged.map fun f =>
  { f with goals := { f.goals with instances := [] } } }
def extra : Listing := inductiveListing%
example : (SpecRankStatementV11.inventory subject model extra declaration fair).isSome = true := kernel_rfl%
example : SpecRankStatementV11.inventory subject model extra declaration dropped = none := kernel_rfl%
example : SpecRankStatementV11.inventory subject model extra declaration vacant = none := kernel_rfl%
end Job

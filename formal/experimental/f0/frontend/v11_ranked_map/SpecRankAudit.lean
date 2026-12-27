import RankedMapInput
import SpecRankStatementV11
import RankAudit

namespace SpecRankAudit
open F0.V11 Lean SpecRankStatementV11

deriving instance ToExpr for Inventory
deriving instance ToJson for Inventory

def needs : List Name :=
  [``SpecRankStatementV11.claim, ``inventory, ``InductiveStatementV11.expand,
   ``SpecRank.read, ``SpecRank.transfer, ``WithinRank.read, ``RankedMap.holds,
   ``Sym.RankedMap.spec, ``Sym.RankedMap.check_sound, ``Sym.RankedMap.goal_sound,
   ``Sym.MapCheck.holds, ``Sym.owes, ``Ranked.Owes.closed, ``Ranked.Owes.leads, ``Ranked.Owes.agrees]

def asked : IO Inventory := do
  let g ← Report.source
  let m ← Report.model
  let some (_, extra) ← Report.expanded | throw (.userError "no declared invariant")
  let some d := SpecRank.read g m | throw (.userError "no spec level")
  let some a := WithinRank.read g m | throw (.userError "no fair map")
  let some inv := inventory g m extra d a | throw (.userError "incomplete inventory")
  return inv

elab "specInventory%" : term => return toExpr (← asked)

end SpecRankAudit

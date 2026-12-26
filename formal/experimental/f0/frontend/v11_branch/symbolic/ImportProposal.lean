import BranchImports
import FairReachSearch
import ExclusionCheck
import BoundaryCheck
import OrdersCheck

/-! Untrusted proposals only. The kernel must reduce the linker on the
original graph and the selected checker on the proposed linked graph. -/
namespace F0.V11.Search.ImportProposal
open Lean Elab Term

def fairTerms (file model : String) : TermElabM (F0.V11.FairReach.Question × F0.V11.FairReach.Evidence) := do
  let .ok g := BranchImports.lower (← graphFile file) model | throwError "import refused"
  let some q := F0.V11.FairReach.readQuestion g model | throwError "fair question refused"
  let some e := Search.FairReach.propose q | throwError "no fair certificate"
  return (q, e)

elab "linkedFair% " path:str model:str : term => do
  return toExpr (← fairTerms path.getString model.getString)

def propose (g : Surface.Graph) (m route : String) : Option (List (Occurrence × Bool)) := do
  match route with
  | "fair" =>
    let q ← F0.V11.FairReach.readQuestion g m
    let e ← Search.FairReach.propose q
    return [(q.place, !e.negative)]
  | "progress" => return [← BranchRegion.decideSource g m]
  | "exclusion" => Exclusion.results g m
  | _ =>
    let ks ← match route with
      | "choices" => LocalChoices.checkSource g m
      | "boundary" => Boundary.checkSource g m
      | "orders" => Orders.checkSource g m
      | _ => none
    return ks.map (·, true)

end F0.V11.Search.ImportProposal

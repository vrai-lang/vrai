import SpockIR.Syntax

namespace CertifiedRun

/- #608. Check the decoded program independently of the parent and the
   provider's proposed answer. Keep this structural traversal in sync with
   certified_strict/order.rs. The engine can observe even an identity bind. -/
mutual
private def stepFree : SpockIR.Step → Bool
  | .yield _ | .stop | .random _ _ _ => true
  | .bind _ _ _ _ => false
  | .let_ _ _ k | .oneOf _ _ k => stepFree k
  | .any bs => branchesFree bs
  | .ite _ t e => stepFree t && stepFree e
  | .match_ _ arms => armsFree arms

private def branchesFree : List SpockIR.Step → Bool
  | [] => true
  | b :: bs => stepFree b && branchesFree bs

private def armsFree : List (SpockIR.Pattern × SpockIR.Step) → Bool
  | [] => true
  | (_, k) :: arms => stepFree k && armsFree arms
end

def continuationFree (p : SpockIR.Program) : Bool :=
  p.actions.all fun a => stepFree a.body

end CertifiedRun

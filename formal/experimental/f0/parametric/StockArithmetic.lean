import StockBinding

namespace Stock.Family
open SourceSem Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def instanceOf (n : Int) (b : Bool) (lo : 0 ≤ n) (hi : n ≤ maxI64) : Input (family n b) :=
  ⟨seed.metadata, annotation n b, context n b, [row ⟨n,0⟩], binding n b lo hi⟩

-- Keep the checked source sites abstract during arithmetic normalization.
private def template := (program seed).get (by decide +kernel)

def plan (n : Int) (b : Bool) : Program :=
  ⟨⟨n,0⟩,⟨-1,1,template.reserve.site⟩,
    ⟨if b then 1 else 0,-1,template.cancel.site⟩,n,n,strengthening n⟩

theorem extracted (n : Int) (b : Bool) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    program (instanceOf n b lo hi) = some (plan n b) := by cases b <;> rfl

theorem bridge (n : Int) (b : Bool) :
    Corresponds (context n b) [row ⟨n,0⟩] (plan n b) := by
  cases b <;> ledger_bridge

#time theorem obligations (n : Int) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    Obligations (plan n true) := by
  simp only [plan, strengthening, ite_true]
  unfold maxI64 at hi
  constructor
  case toClosed => ledger_closure
  case sumDefined => ledger_arithmetic
  case conservation => ledger_arithmetic
  case capacity => ledger_arithmetic

end Stock.Family

import F0Discharge
import LedgerProof

namespace Ledger
open SourceSem

theorem fromRead (g : Surface.Graph) (i : Candidate)
    (ok : (F0.loaded g "conserved").isSome) (hit : (read g i).isSome)
    (d : Corresponds ((F0.loaded g "conserved").get ok).val.1
      ((F0.loaded g "conserved").get ok).val.2 ((read g i).get hit))
    (o : Obligations ((read g i).get hit)) : Safe g "conserved" :=
  establish ((F0.loaded g "conserved").get ok).property d o

macro "ledger_arithmetic" : tactic =>
  `(tactic| (
    simp only [Defined, Preserves, Candidate.holds, Counts.valid, lower, Arm.update,
      F0.defined, minI64, maxI64, Int.negSucc_eq, Int.ofNat_eq_natCast, and_true, true_and]
    intros
    omega))

macro "ledger_closure" : tactic =>
  `(tactic| (
    constructor
    case initial => first | ledger_arithmetic | fail "unresolved initialization"
    case reserveDefined => first | ledger_arithmetic | fail "unresolved reserve definedness"
    case cancelDefined => first | ledger_arithmetic | fail "unresolved cancel definedness"
    case reservePreserved => first | ledger_arithmetic | fail "unresolved reserve preservation"
    case cancelPreserved => first | ledger_arithmetic | fail "unresolved cancel preservation"))

macro "prove_ledger " candidate:term : tactic =>
  `(tactic| (
    apply fromRead _ $candidate (by decide +kernel) (by decide +kernel)
    · ledger_bridge
    · normalize_program
      constructor
      case toClosed => ledger_closure
      case sumDefined => first | ledger_arithmetic | fail "unresolved sum definedness"
      case conservation => first | ledger_arithmetic | fail "unresolved conservation"
      case capacity => first | ledger_arithmetic | fail "unresolved capacity"))

end Ledger

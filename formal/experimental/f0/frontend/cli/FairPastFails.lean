import FairPastReview

namespace FairJob
open F0.V11 FairPastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def front : List V := fairTrace%
def cut : Nat := fairIndex%
def lasso : Loop V := fairLoop%
def answer : Outcome := .refuted front cut lasso
theorem verified : Claim subject model query.request answer :=
  negative_sound (all := states) (tr := front) (n := cut) (l := lasso) bound kernel_rfl%

end FairJob

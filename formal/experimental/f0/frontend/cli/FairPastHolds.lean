import FairPastReview

namespace FairJob
open F0.V11 FairPastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def answer : Outcome := .holds
theorem verified : Claim subject model query.request answer :=
  positive_sound (all := states) (ways := fairWays%) (hs := fairHistories%) bound kernel_rfl%

end FairJob

import V11BranchHelp

/-!
# The plain properties of branching time of the corpus

Four models with one request each. Two are `Full`. In the other two the property fails on a run that the kernel replays, and
`expect` is the one setting that stays open: it is not evidence for the failure.

`run.py` compiles this beside the exported graphs and what `V11BranchSearch` proposes.
-/

namespace F0.V11.BranchTargets
open BranchStatementV11 BranchHelp
set_option Elab.async false
set_option maxRecDepth 65536

def routes : Surface.Graph := inputGraph% "recovery_routes.json"
def parking : Surface.Graph := inputGraph% "fair_recovery.json"
def choices : Surface.Graph := inputGraph% "recovery_choices.json"

/-! ## recovery_routes.spock::can_wait_forever -/

def wait : BranchContext := branched% "recovery_routes.json" "can_wait_forever"

theorem wait_bound : BoundB routes "can_wait_forever" wait.base.scope wait := ⟨kernel_rfl%, rfl⟩

theorem wait_said : said routes "can_wait_forever" = [
    (⟨2, 0⟩, .potentiallyAlways (.atom "State::offline"))] := kernel_rfl%

def waitStates : Tree := tree% "recovery_routes_can_wait_forever.cert.json"

/-- The operator may switch between the two plans forever. -/
theorem wait_holds : SafeB routes "can_wait_forever" wait.base.scope [] [] [⟨2, 0⟩] :=
  and% wait_bound waitStates
      ((safeB_nil wait_bound).mpr (states% wait_bound waitStates))
      (marks% "recovery_routes_can_wait_forever.cert.json" "2.0")

theorem wait_open : pendingOf routes "can_wait_forever" (.holds [] [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem wait_claim : Claim routes "can_wait_forever" .Full [] none [] [] (askedOf routes "can_wait_forever") []
    [⟨2, 0⟩] (.holds [] [] [⟨2, 0⟩]) :=
  wait_open ▸ claim (coverage := wait.base.scope) kernel_rfl% wait_holds

/-! ## recovery_routes.spock::recovery_not_inevitable -/

def must : BranchContext := branched% "recovery_routes.json" "recovery_not_inevitable"

theorem must_bound : BoundB routes "recovery_not_inevitable" must.base.scope must := ⟨kernel_rfl%, rfl⟩

theorem must_said : said routes "recovery_not_inevitable" = [
    (⟨2, 0⟩, .inevitably (.atom "State::serving"))] := kernel_rfl%

def mustStates : Tree := tree% "recovery_routes_recovery_not_inevitable.cert.json"

def mustShown : Failing := failing% "recovery_routes_recovery_not_inevitable.cert.json" "2.0"

/-- PrimaryDown and StandbySync by turns: the model goes on, and never serves. -/
theorem must_fails : ViolationB routes "recovery_not_inevitable" must.base.scope ⟨2, 0⟩ mustShown :=
  fails% must_bound mustStates (states% must_bound mustStates) (marks% "recovery_routes_recovery_not_inevitable.cert.json" "2.0")

theorem must_shown : mustShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem must_open : pendingOf routes "recovery_not_inevitable" (.refuted ⟨2, 0⟩ mustShown) = [] := kernel_rfl%

theorem must_claim : Claim routes "recovery_not_inevitable" (.Projected ("expect", 3) []) [] none [] []
    (askedOf routes "recovery_not_inevitable") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ mustShown) :=
  must_open ▸ claim (coverage := must.base.scope) kernel_rfl% must_fails

/-! ## fair_recovery.spock::ordinary -/

def park : BranchContext := branched% "fair_recovery.json" "ordinary"

theorem park_bound : BoundB parking "ordinary" park.base.scope park := ⟨kernel_rfl%, rfl⟩

theorem park_said : said parking "ordinary" = [
    (⟨3, 0⟩, .possibly (.atom "State::parked"))] := kernel_rfl%

def parkStates : Tree := tree% "fair_recovery_ordinary.cert.json"

/-- One of the two ways parks the job. -/
theorem park_holds : SafeB parking "ordinary" park.base.scope [] [] [⟨3, 0⟩] :=
  and% park_bound parkStates
      ((safeB_nil park_bound).mpr (states% park_bound parkStates))
      (marks% "fair_recovery_ordinary.cert.json" "3.0")

theorem park_open : pendingOf parking "ordinary" (.holds [] [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem park_claim : Claim parking "ordinary" .Full [] none [] [] (askedOf parking "ordinary") []
    [⟨3, 0⟩] (.holds [] [] [⟨3, 0⟩]) :=
  park_open ▸ claim (coverage := park.base.scope) kernel_rfl% park_holds

/-! ## recovery_choices.spock::may_retry_forever -/

def settle : BranchContext := branched% "recovery_choices.json" "may_retry_forever"

theorem settle_bound : BoundB choices "may_retry_forever" settle.base.scope settle := ⟨kernel_rfl%, rfl⟩

theorem settle_said : said choices "may_retry_forever" = [
    (⟨3, 0⟩, .inevitably (.atom "State::settled"))] := kernel_rfl%

def settleStates : Tree := tree% "recovery_choices_may_retry_forever.cert.json"

def settleShown : Failing := failing% "recovery_choices_may_retry_forever.cert.json" "3.0"

/-- Pending and Retrying by turns. -/
theorem settle_fails : ViolationB choices "may_retry_forever" settle.base.scope ⟨3, 0⟩ settleShown :=
  fails% settle_bound settleStates (states% settle_bound settleStates) (marks% "recovery_choices_may_retry_forever.cert.json" "3.0")

theorem settle_shown : settleShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem settle_open : pendingOf choices "may_retry_forever" (.refuted ⟨3, 0⟩ settleShown) = [] := kernel_rfl%

theorem settle_claim : Claim choices "may_retry_forever" (.Projected ("expect", 5) []) [] none [] []
    (askedOf choices "may_retry_forever") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ settleShown) :=
  settle_open ▸ claim (coverage := settle.base.scope) kernel_rfl% settle_fails

end F0.V11.BranchTargets

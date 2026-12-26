import V11BranchHelp

/-!
# The properties of branching time of the corpus

Eight models. Five are `Full`. In three a property fails, as a run or a path that the kernel replays shows, and `expect` stays
open: it is not evidence for the failure. A failure also leaves the other property of `no_rollback` open.

`run.py` compiles this beside the exported graphs and what `V11BranchSearch` proposes.
-/

namespace F0.V11.BranchTargets
open BranchStatementV11 BranchHelp
set_option Elab.async false
set_option maxRecDepth 65536

def routes : Surface.Graph := inputGraph% "recovery_routes.json"
def parking : Surface.Graph := inputGraph% "fair_recovery.json"
def resets : Surface.Graph := inputGraph% "reset_cause.json"
def choices : Surface.Graph := inputGraph% "recovery_choices.json"

/-! ## recovery_routes.spock::can_wait_forever -/

def wait : BranchContext := branched% "recovery_routes.json" "can_wait_forever"

theorem wait_bound : BoundW routes "can_wait_forever" wait.base.scope wait := ⟨kernel_rfl%, rfl⟩

theorem wait_said : said routes "can_wait_forever" = [
    (⟨2, 0⟩, .potentiallyAlways (.atom "State::offline"))] := kernel_rfl%

def waitStates : Tree := tree% "recovery_routes_can_wait_forever.cert.json"

/-- The operator may switch between the two plans forever. -/
theorem wait_holds : SafeW routes "can_wait_forever" wait.base.scope [] [] [⟨2, 0⟩] :=
  and% wait_bound waitStates
      ((safeW_nil wait_bound).mpr (states% wait_bound waitStates))
      (marks% "recovery_routes_can_wait_forever.cert.json" "2.0")

theorem wait_open : pendingOf routes "can_wait_forever" (.holds [] [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem wait_claim : Claim routes "can_wait_forever" .Full [] none [] [] (askedOf routes "can_wait_forever") []
    [⟨2, 0⟩] (.holds [] [] [⟨2, 0⟩]) :=
  wait_open ▸ claim (coverage := wait.base.scope) kernel_rfl% wait_holds

/-! ## recovery_routes.spock::recovery_not_inevitable -/

def must : BranchContext := branched% "recovery_routes.json" "recovery_not_inevitable"

theorem must_bound : BoundW routes "recovery_not_inevitable" must.base.scope must := ⟨kernel_rfl%, rfl⟩

theorem must_said : said routes "recovery_not_inevitable" = [
    (⟨2, 0⟩, .inevitably (.atom "State::serving"))] := kernel_rfl%

def mustStates : Tree := tree% "recovery_routes_recovery_not_inevitable.cert.json"

def mustShown : Failing := failing% "recovery_routes_recovery_not_inevitable.cert.json" "2.0"

/-- PrimaryDown and StandbySync by turns: the model goes on, and never serves. -/
theorem must_fails : ViolationW routes "recovery_not_inevitable" must.base.scope ⟨2, 0⟩ mustShown :=
  fails% must_bound mustStates (states% must_bound mustStates) (marks% "recovery_routes_recovery_not_inevitable.cert.json" "2.0")

theorem must_shown : mustShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem must_open : pendingOf routes "recovery_not_inevitable" (.refuted ⟨2, 0⟩ mustShown) = [] := kernel_rfl%

theorem must_claim : Claim routes "recovery_not_inevitable" (.Projected ("expect", 3) []) [] none [] []
    (askedOf routes "recovery_not_inevitable") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ mustShown) :=
  must_open ▸ claim (coverage := must.base.scope) kernel_rfl% must_fails

/-! ## fair_recovery.spock::ordinary -/

def park : BranchContext := branched% "fair_recovery.json" "ordinary"

theorem park_bound : BoundW parking "ordinary" park.base.scope park := ⟨kernel_rfl%, rfl⟩

theorem park_said : said parking "ordinary" = [
    (⟨3, 0⟩, .possibly (.atom "State::parked"))] := kernel_rfl%

def parkStates : Tree := tree% "fair_recovery_ordinary.cert.json"

/-- One of the two ways parks the job. -/
theorem park_holds : SafeW parking "ordinary" park.base.scope [] [] [⟨3, 0⟩] :=
  and% park_bound parkStates
      ((safeW_nil park_bound).mpr (states% park_bound parkStates))
      (marks% "fair_recovery_ordinary.cert.json" "3.0")

theorem park_open : pendingOf parking "ordinary" (.holds [] [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem park_claim : Claim parking "ordinary" .Full [] none [] [] (askedOf parking "ordinary") []
    [⟨3, 0⟩] (.holds [] [] [⟨3, 0⟩]) :=
  park_open ▸ claim (coverage := park.base.scope) kernel_rfl% park_holds

/-! ## recovery_choices.spock::may_retry_forever -/

def settle : BranchContext := branched% "recovery_choices.json" "may_retry_forever"

theorem settle_bound : BoundW choices "may_retry_forever" settle.base.scope settle := ⟨kernel_rfl%, rfl⟩

theorem settle_said : said choices "may_retry_forever" = [
    (⟨3, 0⟩, .inevitably (.atom "State::settled"))] := kernel_rfl%

def settleStates : Tree := tree% "recovery_choices_may_retry_forever.cert.json"

def settleShown : Failing := failing% "recovery_choices_may_retry_forever.cert.json" "3.0"

/-- Pending and Retrying by turns. -/
theorem settle_fails : ViolationW choices "may_retry_forever" settle.base.scope ⟨3, 0⟩ settleShown :=
  fails% settle_bound settleStates (states% settle_bound settleStates) (marks% "recovery_choices_may_retry_forever.cert.json" "3.0")

theorem settle_shown : settleShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem settle_open : pendingOf choices "may_retry_forever" (.refuted ⟨3, 0⟩ settleShown) = [] := kernel_rfl%

theorem settle_claim : Claim choices "may_retry_forever" (.Projected ("expect", 5) []) [] none [] []
    (askedOf choices "may_retry_forever") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ settleShown) :=
  settle_open ▸ claim (coverage := settle.base.scope) kernel_rfl% settle_fails

/-! ## recovery_routes.spock::every_site_recoverable -/

def route : BranchContext := branched% "recovery_routes.json" "every_site_recoverable"

theorem route_bound : BoundW routes "every_site_recoverable" route.base.scope route := ⟨kernel_rfl%, rfl⟩

theorem route_said : said routes "every_site_recoverable" = [
    (⟨2, 0⟩, .alwaysBranch (.possibly (.atom "State::serving")))] := kernel_rfl%

def routeStates : Tree := tree% "recovery_routes_every_site_recoverable.cert.json"

/-- Service can be reached from each state, although a run can stay away from it. -/
theorem route_holds : SafeW routes "every_site_recoverable" route.base.scope [] [] [⟨2, 0⟩] :=
  and% route_bound routeStates
      ((safeW_nil route_bound).mpr (states% route_bound routeStates))
      (marks% "recovery_routes_every_site_recoverable.cert.json" "2.0")

theorem route_open : pendingOf routes "every_site_recoverable" (.holds [] [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem route_claim : Claim routes "every_site_recoverable" .Full [] none [] [] (askedOf routes "every_site_recoverable") []
    [⟨2, 0⟩] (.holds [] [] [⟨2, 0⟩]) :=
  route_open ▸ claim (coverage := route.base.scope) kernel_rfl% route_holds

/-! ## reset_cause.spock::same_open_reader -/

def reader : BranchContext := branched% "reset_cause.json" "same_open_reader"

theorem reader_bound : BoundW resets "same_open_reader" reader.base.scope reader := ⟨kernel_rfl%, rfl⟩

theorem reader_said : said resets "same_open_reader" = [
    (⟨3, 0⟩, .possibly (.and (.and (.atom "State::listening") (.possiblyNext (.atom "State::completed"))) (.possiblyNext (.atom "State::withdrew"))))] := kernel_rfl%

def readerStates : Tree := tree% "reset_cause_same_open_reader.cert.json"

/-- The open handle closes in both ways. The two next states differ, and the state before them is one. -/
theorem reader_holds : SafeW resets "same_open_reader" reader.base.scope [] [] [⟨3, 0⟩] :=
  and% reader_bound readerStates
      ((safeW_nil reader_bound).mpr (states% reader_bound readerStates))
      (marks% "reset_cause_same_open_reader.cert.json" "3.0")

theorem reader_open : pendingOf resets "same_open_reader" (.holds [] [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem reader_claim : Claim resets "same_open_reader" .Full [] none [] [] (askedOf resets "same_open_reader") []
    [⟨3, 0⟩] (.holds [] [] [⟨3, 0⟩]) :=
  reader_open ▸ claim (coverage := reader.base.scope) kernel_rfl% reader_holds

/-! ## recovery_choices.spock::recoverable -/

def exits : BranchContext := branched% "recovery_choices.json" "recoverable"

theorem exits_bound : BoundW choices "recoverable" exits.base.scope exits := ⟨kernel_rfl%, rfl⟩

theorem exits_said : said choices "recoverable" = [
    (⟨3, 0⟩, .alwaysBranch (.implies (.atom "State::pending") (.and (.possibly (.atom "State::settled")) (.possibly (.atom "State::cancelled"))))),
    (⟨3, 1⟩, .possiblyWithin 1 (.atom "State::settled"))] := kernel_rfl%

def exitsStates : Tree := tree% "recovery_choices_recoverable.cert.json"

/-- Both exits stay possible while it is pending, and one change is enough to settle. -/
theorem exits_holds : SafeW choices "recoverable" exits.base.scope [] [] [⟨3, 0⟩, ⟨3, 1⟩] :=
  and% exits_bound exitsStates
      (and% exits_bound exitsStates
      ((safeW_nil exits_bound).mpr (states% exits_bound exitsStates))
      (marks% "recovery_choices_recoverable.cert.json" "3.1"))
      (marks% "recovery_choices_recoverable.cert.json" "3.0")

theorem exits_open : pendingOf choices "recoverable" (.holds [] [] [⟨3, 0⟩, ⟨3, 1⟩]) = [] := kernel_rfl%

theorem exits_claim : Claim choices "recoverable" .Full [] none [] [] (askedOf choices "recoverable") []
    [⟨3, 0⟩, ⟨3, 1⟩] (.holds [] [] [⟨3, 0⟩, ⟨3, 1⟩]) :=
  exits_open ▸ claim (coverage := exits.base.scope) kernel_rfl% exits_holds

/-! ## recovery_choices.spock::no_rollback -/

def stuck : BranchContext := branched% "recovery_choices.json" "no_rollback"

theorem stuck_bound : BoundW choices "no_rollback" stuck.base.scope stuck := ⟨kernel_rfl%, rfl⟩

theorem stuck_said : said choices "no_rollback" = [
    (⟨3, 0⟩, .alwaysBranch (.implies (.atom "State::pending") (.and (.possibly (.atom "State::settled")) (.possibly (.atom "State::cancelled"))))),
    (⟨3, 1⟩, .possiblyWithin 1 (.atom "State::settled"))] := kernel_rfl%

def stuckStates : Tree := tree% "recovery_choices_no_rollback.cert.json"

def stuckShown : Failing := failing% "recovery_choices_no_rollback.cert.json" "3.0"

/-- The start is pending, and no run from it is cancelled. -/
theorem stuck_fails : ViolationW choices "no_rollback" stuck.base.scope ⟨3, 0⟩ stuckShown :=
  fails% stuck_bound stuckStates (states% stuck_bound stuckStates) (marks% "recovery_choices_no_rollback.cert.json" "3.0")

theorem stuck_shown : stuckShown = .path [phase 0] := kernel_rfl%

theorem stuck_open : pendingOf choices "no_rollback" (.refuted ⟨3, 0⟩ stuckShown) = [] := kernel_rfl%

theorem stuck_claim : Claim choices "no_rollback" (.Projected ("properties", 3) [("expect", 5)]) [] none [] []
    (askedOf choices "no_rollback") [] [⟨3, 0⟩, ⟨3, 1⟩] (.refuted ⟨3, 0⟩ stuckShown) :=
  stuck_open ▸ claim (coverage := stuck.base.scope) kernel_rfl% stuck_fails

end F0.V11.BranchTargets

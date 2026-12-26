import V11ProbHelp

/-!
# The questions about chances of the corpus

Five models with eight questions, and each question has a verdict for all weights. The two models of `retry_delivery.spock` have the
same states and the same steps (`same_steps`). What tells them apart is which choices there are (`coin_choices`,
`refuse_choices`): a retry that fails is an outcome in one, and in the other the scheduler can also pick to stay.

`run.py` compiles this beside the exported graphs and what `V11ProbSearch` proposes.
-/

namespace F0.V11.ProbTargets
open ProbStatementV11 ProbHelp
open BranchHelp (askedOf)
set_option Elab.async false
set_option maxRecDepth 65536

def delivery : Surface.Graph := inputGraph% "retry_delivery.json"
def retrying : Surface.Graph := inputGraph% "retrying_delivery.json"

/-! ## retry_delivery.spock::fair_coin -/

def coin : ProbContext := questioned% "retry_delivery.json" "fair_coin"

theorem coin_bound : BoundQ delivery "fair_coin" coin.base.scope coin := ⟨kernel_rfl%, rfl⟩

theorem coin_asks : asks delivery "fair_coin" = [
    (⟨3, 0⟩, .almostSurely, "State::arrived")] := kernel_rfl%

def coinStates : Tree := tree% "retry_delivery_fair_coin.cert.json"

theorem coin_safe : SafeQ delivery "fair_coin" coin.base.scope [] := safe% coin_bound coinStates

/-- Every retry may deliver, and there is nothing else to pick. So the chance of no delivery goes to zero, for every chance that a retry
has and whatever the scheduler does. -/
theorem coin_holds : SafeQ delivery "fair_coin" coin.base.scope [⟨3, 0⟩] :=
  yes% coin_bound coinStates coin_safe
    (odds% "retry_delivery_fair_coin.cert.json" "3.0")

theorem coin_open : pendingOf delivery "fair_coin" (.holds [⟨3, 0⟩]) = [] := kernel_rfl%

theorem coin_claim : Claim delivery "fair_coin" .Full [] none [] [] (askedOf delivery "fair_coin") [] []
    [⟨3, 0⟩] (.holds [⟨3, 0⟩]) :=
  coin_open ▸ claim (coverage := coin.base.scope) kernel_rfl% coin_holds

/-! ## retry_delivery.spock::scheduler_can_refuse -/

def refuse : ProbContext := questioned% "retry_delivery.json" "scheduler_can_refuse"

theorem refuse_bound : BoundQ delivery "scheduler_can_refuse" refuse.base.scope refuse := ⟨kernel_rfl%, rfl⟩

theorem refuse_asks : asks delivery "scheduler_can_refuse" = [
    (⟨3, 0⟩, .almostSurely, "State::arrived")] := kernel_rfl%

def refuseStates : Tree := tree% "retry_delivery_scheduler_can_refuse.cert.json"

theorem refuse_safe : SafeQ delivery "scheduler_can_refuse" refuse.base.scope [] := safe% refuse_bound refuseStates

/-- The scheduler may leave the state as it is forever. -/
theorem refuse_fails : ViolationQ delivery "scheduler_can_refuse" refuse.base.scope ⟨3, 0⟩ (.con 0 [.bool false]) :=
  no% refuse_bound refuseStates refuse_safe (odds% "retry_delivery_scheduler_can_refuse.cert.json" "3.0")

theorem refuse_open : pendingOf delivery "scheduler_can_refuse" (.refuted ⟨3, 0⟩ (.con 0 [.bool false])) = [] := kernel_rfl%

theorem refuse_claim : Claim delivery "scheduler_can_refuse" (.Projected ("expect", 4) []) [] none [] [] (askedOf delivery "scheduler_can_refuse") [] []
    [⟨3, 0⟩] (.refuted ⟨3, 0⟩ (.con 0 [.bool false])) :=
  refuse_open ▸ claim (coverage := refuse.base.scope) kernel_rfl% refuse_fails

/-! ## A coin and a refusal -/

def waiting : V := .con 0 [.bool false]
def arrived : V := .con 0 [.bool true]

/-- One choice with two outcomes. -/
theorem coin_choices : coin.base.choices waiting = [[waiting, arrived]] := kernel_rfl%

/-- And a second choice with one of them. -/
theorem refuse_choices : refuse.base.choices waiting = [[waiting, arrived], [waiting]] := kernel_rfl%

/-- The steps are the same, so nothing that reads only the steps can tell the two models apart. -/
theorem same_steps : coin.base.edges waiting = refuse.base.edges waiting ∧ coin.base.edges arrived = refuse.base.edges arrived ∧
    coin.base.starts = refuse.base.starts := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## retrying_delivery.spock::retry -/

def retry : ProbContext := questioned% "retrying_delivery.json" "retry"

theorem retry_bound : BoundQ retrying "retry" retry.base.scope retry := ⟨kernel_rfl%, rfl⟩

theorem retry_asks : asks retrying "retry" = [
    (⟨4, 0⟩, .almostSurely, "State::delivered"),
    (⟨4, 1⟩, .positivelyAll, "State::delivered")] := kernel_rfl%

def retryStates : Tree := tree% "retrying_delivery_retry.cert.json"

theorem retry_safe : SafeQ retrying "retry" retry.base.scope [] := safe% retry_bound retryStates

/-- As `fair_coin`, with the self-loop written as `self`. -/
theorem retry_holds : SafeQ retrying "retry" retry.base.scope [⟨4, 0⟩, ⟨4, 1⟩] :=
  yes% retry_bound retryStates (yes% retry_bound retryStates retry_safe
    (odds% "retrying_delivery_retry.cert.json" "4.1"))
    (odds% "retrying_delivery_retry.cert.json" "4.0")

theorem retry_open : pendingOf retrying "retry" (.holds [⟨4, 0⟩, ⟨4, 1⟩]) = [] := kernel_rfl%

theorem retry_claim : Claim retrying "retry" .Full [] none [] [] (askedOf retrying "retry") [] []
    [⟨4, 0⟩, ⟨4, 1⟩] (.holds [⟨4, 0⟩, ⟨4, 1⟩]) :=
  retry_open ▸ claim (coverage := retry.base.scope) kernel_rfl% retry_holds

/-! ## retrying_delivery.spock::may_park -/

def park : ProbContext := questioned% "retrying_delivery.json" "may_park"

theorem park_bound : BoundQ retrying "may_park" park.base.scope park := ⟨kernel_rfl%, rfl⟩

theorem park_asks : asks retrying "may_park" = [
    (⟨4, 0⟩, .positivelyExists, "State::delivered"),
    (⟨4, 1⟩, .positivelyAll, "State::delivered")] := kernel_rfl%

def parkStates : Tree := tree% "retrying_delivery_may_park.cert.json"

theorem park_safe : SafeQ retrying "may_park" park.base.scope [] := safe% park_bound parkStates

/-- Some scheduler retries, and then it may arrive. -/
theorem park_holds : SafeQ retrying "may_park" park.base.scope [⟨4, 0⟩] :=
  yes% park_bound parkStates park_safe
    (odds% "retrying_delivery_may_park.cert.json" "4.0")

theorem park_open : pendingOf retrying "may_park" (.holds [⟨4, 0⟩]) = [] := kernel_rfl%

theorem park_claim : Claim retrying "may_park" (.Projected ("properties", 4) [("expect", 6)]) [] none [] [] (askedOf retrying "may_park") [] []
    [⟨4, 0⟩, ⟨4, 1⟩] (.holds [⟨4, 0⟩]) :=
  park_open ▸ claim (coverage := park.base.scope) kernel_rfl% park_holds

/-- One that parks forever has no chance at all. -/
theorem park_fails : ViolationQ retrying "may_park" park.base.scope ⟨4, 1⟩ (.con 0 [.con 0 []]) :=
  no% park_bound parkStates park_safe (odds% "retrying_delivery_may_park.cert.json" "4.1")

theorem park_miss_open : pendingOf retrying "may_park" (.refuted ⟨4, 1⟩ (.con 0 [.con 0 []])) = [] := kernel_rfl%

theorem park_miss_claim : Claim retrying "may_park" (.Projected ("properties", 4) [("expect", 6)]) [] none [] [] (askedOf retrying "may_park") [] []
    [⟨4, 0⟩, ⟨4, 1⟩] (.refuted ⟨4, 1⟩ (.con 0 [.con 0 []])) :=
  park_miss_open ▸ claim (coverage := park.base.scope) kernel_rfl% park_fails

/-! ## retrying_delivery.spock::may_lose -/

def lose : ProbContext := questioned% "retrying_delivery.json" "may_lose"

theorem lose_bound : BoundQ retrying "may_lose" lose.base.scope lose := ⟨kernel_rfl%, rfl⟩

theorem lose_asks : asks retrying "may_lose" = [
    (⟨4, 0⟩, .positivelyAll, "State::delivered"),
    (⟨4, 1⟩, .almostSurely, "State::delivered")] := kernel_rfl%

def loseStates : Tree := tree% "retrying_delivery_may_lose.cert.json"

theorem lose_safe : SafeQ retrying "may_lose" lose.base.scope [] := safe% lose_bound loseStates

/-- Each of the two choices may deliver at once. -/
theorem lose_holds : SafeQ retrying "may_lose" lose.base.scope [⟨4, 0⟩] :=
  yes% lose_bound loseStates lose_safe
    (odds% "retrying_delivery_may_lose.cert.json" "4.0")

theorem lose_open : pendingOf retrying "may_lose" (.holds [⟨4, 0⟩]) = [] := kernel_rfl%

theorem lose_claim : Claim retrying "may_lose" (.Projected ("properties", 4) [("expect", 6)]) [] none [] [] (askedOf retrying "may_lose") [] []
    [⟨4, 0⟩, ⟨4, 1⟩] (.holds [⟨4, 0⟩]) :=
  lose_open ▸ claim (coverage := lose.base.scope) kernel_rfl% lose_holds

/-- The second choice may lose the message for good, before it is delivered. -/
theorem lose_fails : ViolationQ retrying "may_lose" lose.base.scope ⟨4, 1⟩ (.con 0 [.con 0 []]) :=
  no% lose_bound loseStates lose_safe (odds% "retrying_delivery_may_lose.cert.json" "4.1")

theorem lose_miss_open : pendingOf retrying "may_lose" (.refuted ⟨4, 1⟩ (.con 0 [.con 0 []])) = [] := kernel_rfl%

theorem lose_miss_claim : Claim retrying "may_lose" (.Projected ("properties", 4) [("expect", 6)]) [] none [] [] (askedOf retrying "may_lose") [] []
    [⟨4, 0⟩, ⟨4, 1⟩] (.refuted ⟨4, 1⟩ (.con 0 [.con 0 []])) :=
  lose_miss_open ▸ claim (coverage := lose.base.scope) kernel_rfl% lose_fails

end F0.V11.ProbTargets

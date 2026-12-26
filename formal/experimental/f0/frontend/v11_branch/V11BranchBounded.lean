import V11BranchHelp

/-!
# Within a bound

The models of `controls/bounded.spock`. A bound counts how often the state changes on the way, not how long that takes.
`just engine` asks the Rust engine for the same verdicts.
-/

namespace F0.V11.BranchBounded
open BranchStatementV11 BranchHelp
set_option Elab.async false
set_option maxRecDepth 65536

def bounds : Surface.Graph := inputGraph% "bounded.json"

/-! ## bounded.spock::bounded -/

def near : BranchContext := branched% "bounded.json" "bounded"

theorem near_bound : BoundW bounds "bounded" near.base.scope near := ⟨kernel_rfl%, rfl⟩

theorem near_said : said bounds "bounded" = [
    (⟨3, 0⟩, .possiblyWithin 2 (.atom "State::town")),
    (⟨3, 1⟩, .not (.possiblyWithin 1 (.atom "State::town"))),
    (⟨3, 2⟩, .alwaysWithin 1 (.not (.atom "State::town"))),
    (⟨3, 3⟩, .alwaysBranch (.possiblyWithin 3 (.atom "State::town"))),
    (⟨3, 4⟩, .possiblyWithin 0 (.possiblyWithin 2 (.atom "State::town"))),
    (⟨3, 5⟩, .alwaysBranch (.implies (.atom "State::road") (.inevitablyWithin 1 (.atom "State::town")))),
    (⟨3, 6⟩, .alwaysBranch (.implies (.atom "State::ring") (.inevitablyWithin 1 (.possiblyWithin 1 (.atom "State::road"))))),
    (⟨3, 7⟩, .atom "State::home")] := kernel_rfl%

def nearStates : Tree := tree% "bounded_bounded.cert.json"

/-- The nearest bound counts, and a deadline runs from every place. Waiting at Road is no change. -/
theorem near_holds : SafeW bounds "bounded" near.base.scope [] [] [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 6⟩, ⟨3, 7⟩] :=
  and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      (and% near_bound nearStates
      ((safeW_nil near_bound).mpr (states% near_bound nearStates))
      (marks% "bounded_bounded.cert.json" "3.7"))
      (marks% "bounded_bounded.cert.json" "3.6"))
      (marks% "bounded_bounded.cert.json" "3.5"))
      (marks% "bounded_bounded.cert.json" "3.4"))
      (marks% "bounded_bounded.cert.json" "3.3"))
      (marks% "bounded_bounded.cert.json" "3.2"))
      (marks% "bounded_bounded.cert.json" "3.1"))
      (marks% "bounded_bounded.cert.json" "3.0")

theorem near_open : pendingOf bounds "bounded" (.holds [] [] [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 6⟩, ⟨3, 7⟩]) = [] := kernel_rfl%

theorem near_claim : Claim bounds "bounded" .Full [] none [] [] (askedOf bounds "bounded") []
    [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 6⟩, ⟨3, 7⟩] (.holds [] [] [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 6⟩, ⟨3, 7⟩]) :=
  near_open ▸ claim (coverage := near.base.scope) kernel_rfl% near_holds

/-! ## bounded.spock::too_soon -/

def soon : BranchContext := branched% "bounded.json" "too_soon"

theorem soon_bound : BoundW bounds "too_soon" soon.base.scope soon := ⟨kernel_rfl%, rfl⟩

theorem soon_said : said bounds "too_soon" = [
    (⟨3, 0⟩, .possiblyWithin 1 (.atom "State::town"))] := kernel_rfl%

def soonStates : Tree := tree% "bounded_too_soon.cert.json"

def soonShown : Failing := failing% "bounded_too_soon.cert.json" "3.0"

/-- One change leads to Road or to Ring. No single run shows that. -/
theorem soon_fails : ViolationW bounds "too_soon" soon.base.scope ⟨3, 0⟩ soonShown :=
  fails% soon_bound soonStates (states% soon_bound soonStates) (marks% "bounded_too_soon.cert.json" "3.0")

theorem soon_shown : soonShown = .start (phase 0) := kernel_rfl%

theorem soon_open : pendingOf bounds "too_soon" (.refuted ⟨3, 0⟩ soonShown) = [] := kernel_rfl%

theorem soon_claim : Claim bounds "too_soon" (.Projected ("expect", 4) []) [] none [] []
    (askedOf bounds "too_soon") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ soonShown) :=
  soon_open ▸ claim (coverage := soon.base.scope) kernel_rfl% soon_fails

/-! ## bounded.spock::not_away_for_two -/

def away : BranchContext := branched% "bounded.json" "not_away_for_two"

theorem away_bound : BoundW bounds "not_away_for_two" away.base.scope away := ⟨kernel_rfl%, rfl⟩

theorem away_said : said bounds "not_away_for_two" = [
    (⟨3, 0⟩, .alwaysWithin 2 (.not (.atom "State::town")))] := kernel_rfl%

def awayStates : Tree := tree% "bounded_not_away_for_two.cert.json"

def awayShown : Failing := failing% "bounded_not_away_for_two.cert.json" "3.0"

/-- Home, Road, Town: two changes, last state first. -/
theorem away_fails : ViolationW bounds "not_away_for_two" away.base.scope ⟨3, 0⟩ awayShown :=
  fails% away_bound awayStates (states% away_bound awayStates) (marks% "bounded_not_away_for_two.cert.json" "3.0")

theorem away_shown : awayShown = .path [phase 3, phase 2, phase 0] := kernel_rfl%

theorem away_open : pendingOf bounds "not_away_for_two" (.refuted ⟨3, 0⟩ awayShown) = [] := kernel_rfl%

theorem away_claim : Claim bounds "not_away_for_two" (.Projected ("expect", 4) []) [] none [] []
    (askedOf bounds "not_away_for_two") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ awayShown) :=
  away_open ▸ claim (coverage := away.base.scope) kernel_rfl% away_fails

/-! ## bounded.spock::round_for_five -/

def round : BranchContext := branched% "bounded.json" "round_for_five"

theorem round_bound : BoundW bounds "round_for_five" round.base.scope round := ⟨kernel_rfl%, rfl⟩

theorem round_said : said bounds "round_for_five" = [
    (⟨3, 0⟩, .inevitablyWithin 5 (.atom "State::town"))] := kernel_rfl%

def roundStates : Tree := tree% "bounded_round_for_five.cert.json"

def roundShown : Failing := failing% "bounded_round_for_five.cert.json" "3.0"

/-- Home and Ring by turns never reach Town, so no bound helps. -/
theorem round_fails : ViolationW bounds "round_for_five" round.base.scope ⟨3, 0⟩ roundShown :=
  fails% round_bound roundStates (states% round_bound roundStates) (marks% "bounded_round_for_five.cert.json" "3.0")

theorem round_shown : roundShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem round_open : pendingOf bounds "round_for_five" (.refuted ⟨3, 0⟩ roundShown) = [] := kernel_rfl%

theorem round_claim : Claim bounds "round_for_five" (.Projected ("expect", 4) []) [] none [] []
    (askedOf bounds "round_for_five") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ roundShown) :=
  round_open ▸ claim (coverage := round.base.scope) kernel_rfl% round_fails

/-! ## bounded.spock::straight -/

def straight : BranchContext := branched% "bounded.json" "straight"

theorem straight_bound : BoundW bounds "straight" straight.base.scope straight := ⟨kernel_rfl%, rfl⟩

theorem straight_said : said bounds "straight" = [
    (⟨3, 0⟩, .inevitablyWithin 2 (.atom "State::town"))] := kernel_rfl%

def straightStates : Tree := tree% "bounded_straight.cert.json"

/-- Without Ring there is one way, and it has two changes. -/
theorem straight_holds : SafeW bounds "straight" straight.base.scope [] [] [⟨3, 0⟩] :=
  and% straight_bound straightStates
      ((safeW_nil straight_bound).mpr (states% straight_bound straightStates))
      (marks% "bounded_straight.cert.json" "3.0")

theorem straight_open : pendingOf bounds "straight" (.holds [] [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem straight_claim : Claim bounds "straight" .Full [] none [] [] (askedOf bounds "straight") []
    [⟨3, 0⟩] (.holds [] [] [⟨3, 0⟩]) :=
  straight_open ▸ claim (coverage := straight.base.scope) kernel_rfl% straight_holds

/-! ## bounded.spock::too_slow -/

def slow : BranchContext := branched% "bounded.json" "too_slow"

theorem slow_bound : BoundW bounds "too_slow" slow.base.scope slow := ⟨kernel_rfl%, rfl⟩

theorem slow_said : said bounds "too_slow" = [
    (⟨3, 0⟩, .inevitablyWithin 1 (.atom "State::town"))] := kernel_rfl%

def slowStates : Tree := tree% "bounded_too_slow.cert.json"

def slowShown : Failing := failing% "bounded_too_slow.cert.json" "3.0"

/-- After one change the run is at Road. -/
theorem slow_fails : ViolationW bounds "too_slow" slow.base.scope ⟨3, 0⟩ slowShown :=
  fails% slow_bound slowStates (states% slow_bound slowStates) (marks% "bounded_too_slow.cert.json" "3.0")

theorem slow_shown : slowShown = .path [phase 2, phase 0] := kernel_rfl%

theorem slow_open : pendingOf bounds "too_slow" (.refuted ⟨3, 0⟩ slowShown) = [] := kernel_rfl%

theorem slow_claim : Claim bounds "too_slow" (.Projected ("expect", 4) []) [] none [] []
    (askedOf bounds "too_slow") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ slowShown) :=
  slow_open ▸ claim (coverage := slow.base.scope) kernel_rfl% slow_fails

/-! ## bounded.spock::ends_in_town -/

def ends : BranchContext := branched% "bounded.json" "ends_in_town"

theorem ends_bound : BoundW bounds "ends_in_town" ends.base.scope ends := ⟨kernel_rfl%, rfl⟩

theorem ends_said : said bounds "ends_in_town" = [
    (⟨3, 0⟩, .inevitablyWithin 5 (.atom "State::lost"))] := kernel_rfl%

def endsStates : Tree := tree% "bounded_ends_in_town.cert.json"

def endsShown : Failing := failing% "bounded_ends_in_town.cert.json" "3.0"

/-- The run stays at Town before it has changed five times. -/
theorem ends_fails : ViolationW bounds "ends_in_town" ends.base.scope ⟨3, 0⟩ endsShown :=
  fails% ends_bound endsStates (states% ends_bound endsStates) (marks% "bounded_ends_in_town.cert.json" "3.0")

theorem ends_shown : endsShown = .run ⟨[phase 0, phase 2], phase 3, []⟩ := kernel_rfl%

theorem ends_open : pendingOf bounds "ends_in_town" (.refuted ⟨3, 0⟩ endsShown) = [] := kernel_rfl%

theorem ends_claim : Claim bounds "ends_in_town" (.Projected ("expect", 4) []) [] none [] []
    (askedOf bounds "ends_in_town") [] [⟨3, 0⟩] (.refuted ⟨3, 0⟩ endsShown) :=
  ends_open ▸ claim (coverage := ends.base.scope) kernel_rfl% ends_fails

end F0.V11.BranchBounded

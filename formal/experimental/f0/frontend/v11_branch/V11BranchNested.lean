import V11BranchHelp

/-!
# One operator inside another

The models of `controls/nested.spock`. The inner formula is decided at every state, and the outer one over what that gives.
`just engine` asks the Rust engine for the same verdicts.
-/

namespace F0.V11.BranchNested
open BranchStatementV11 BranchHelp
set_option Elab.async false
set_option maxRecDepth 65536

def nested : Surface.Graph := inputGraph% "nested.json"

/-! ## nested.spock::nested -/

def all : BranchContext := branched% "nested.json" "nested"

theorem all_bound : BoundW nested "nested" all.base.scope all := ⟨kernel_rfl%, rfl⟩

theorem all_said : said nested "nested" = [
    (⟨2, 0⟩, .alwaysBranch (.possibly (.atom "State::town"))),
    (⟨2, 1⟩, .possibly (.alwaysBranch (.atom "State::town"))),
    (⟨2, 2⟩, .possiblyNext (.possiblyNext (.atom "State::home"))),
    (⟨2, 3⟩, .possibly (.and (.possiblyNext (.atom "State::ring")) (.possiblyNext (.atom "State::road")))),
    (⟨2, 4⟩, .potentiallyAlways (.or (.possiblyNext (.atom "State::ring")) (.possiblyNext (.atom "State::home")))),
    (⟨2, 5⟩, .alwaysBranch (.implies (.atom "State::road") (.inevitably (.atom "State::town")))),
    (⟨2, 6⟩, .alwaysBranch (.not (.possibly (.atom "State::lost")))),
    (⟨2, 7⟩, .alwaysBranch (.possibly (.alwaysBranch (.inevitably (.atom "State::town")))))] := kernel_rfl%

def allStates : Tree := tree% "nested_nested.cert.json"

/-- Each operator around another one. The sixth is written with `always`, and the last is three deep. -/
theorem all_holds : SafeW nested "nested" all.base.scope [] [] [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩] :=
  and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      (and% all_bound allStates
      ((safeW_nil all_bound).mpr (states% all_bound allStates))
      (marks% "nested_nested.cert.json" "2.7"))
      (marks% "nested_nested.cert.json" "2.6"))
      (marks% "nested_nested.cert.json" "2.5"))
      (marks% "nested_nested.cert.json" "2.4"))
      (marks% "nested_nested.cert.json" "2.3"))
      (marks% "nested_nested.cert.json" "2.2"))
      (marks% "nested_nested.cert.json" "2.1"))
      (marks% "nested_nested.cert.json" "2.0")

theorem all_open : pendingOf nested "nested" (.holds [] [] [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩]) = [] := kernel_rfl%

theorem all_claim : Claim nested "nested" .Full [] none [] [] (askedOf nested "nested") []
    [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩] (.holds [] [] [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩]) :=
  all_open ▸ claim (coverage := all.base.scope) kernel_rfl% all_holds

/-! ## nested.spock::no_way_back -/

def back : BranchContext := branched% "nested.json" "no_way_back"

theorem back_bound : BoundW nested "no_way_back" back.base.scope back := ⟨kernel_rfl%, rfl⟩

theorem back_said : said nested "no_way_back" = [
    (⟨2, 0⟩, .alwaysBranch (.possibly (.atom "State::home")))] := kernel_rfl%

def backStates : Tree := tree% "nested_no_way_back.cert.json"

def backShown : Failing := failing% "nested_no_way_back.cert.json" "2.0"

/-- Home, then Road, last state first. There the inner formula is false. -/
theorem back_fails : ViolationW nested "no_way_back" back.base.scope ⟨2, 0⟩ backShown :=
  fails% back_bound backStates (states% back_bound backStates) (marks% "nested_no_way_back.cert.json" "2.0")

theorem back_shown : backShown = .path [phase 2, phase 0] := kernel_rfl%

theorem back_open : pendingOf nested "no_way_back" (.refuted ⟨2, 0⟩ backShown) = [] := kernel_rfl%

theorem back_claim : Claim nested "no_way_back" (.Projected ("expect", 3) []) [] none [] []
    (askedOf nested "no_way_back") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ backShown) :=
  back_open ▸ claim (coverage := back.base.scope) kernel_rfl% back_fails

/-! ## nested.spock::not_in_the_end -/

def last : BranchContext := branched% "nested.json" "not_in_the_end"

theorem last_bound : BoundW nested "not_in_the_end" last.base.scope last := ⟨kernel_rfl%, rfl⟩

theorem last_said : said nested "not_in_the_end" = [
    (⟨2, 0⟩, .inevitably (.alwaysBranch (.atom "State::town")))] := kernel_rfl%

def lastStates : Tree := tree% "nested_not_in_the_end.cert.json"

def lastShown : Failing := failing% "nested_not_in_the_end.cert.json" "2.0"

/-- Home and Ring by turns: the inner formula is false at both. -/
theorem last_fails : ViolationW nested "not_in_the_end" last.base.scope ⟨2, 0⟩ lastShown :=
  fails% last_bound lastStates (states% last_bound lastStates) (marks% "nested_not_in_the_end.cert.json" "2.0")

theorem last_shown : lastShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem last_open : pendingOf nested "not_in_the_end" (.refuted ⟨2, 0⟩ lastShown) = [] := kernel_rfl%

theorem last_claim : Claim nested "not_in_the_end" (.Projected ("expect", 3) []) [] none [] []
    (askedOf nested "not_in_the_end") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ lastShown) :=
  last_open ▸ claim (coverage := last.base.scope) kernel_rfl% last_fails

/-! ## nested.spock::not_every_way -/

def every : BranchContext := branched% "nested.json" "not_every_way"

theorem every_bound : BoundW nested "not_every_way" every.base.scope every := ⟨kernel_rfl%, rfl⟩

theorem every_said : said nested "not_every_way" = [
    (⟨2, 0⟩, .alwaysBranch (.inevitably (.atom "State::town")))] := kernel_rfl%

def everyStates : Tree := tree% "nested_not_every_way.cert.json"

def everyShown : Failing := failing% "nested_not_every_way.cert.json" "2.0"

/-- The path ends where it begins, since the inner formula is false at the start. -/
theorem every_fails : ViolationW nested "not_every_way" every.base.scope ⟨2, 0⟩ everyShown :=
  fails% every_bound everyStates (states% every_bound everyStates) (marks% "nested_not_every_way.cert.json" "2.0")

theorem every_shown : everyShown = .path [phase 0] := kernel_rfl%

theorem every_open : pendingOf nested "not_every_way" (.refuted ⟨2, 0⟩ everyShown) = [] := kernel_rfl%

theorem every_claim : Claim nested "not_every_way" (.Projected ("expect", 3) []) [] none [] []
    (askedOf nested "not_every_way") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ everyShown) :=
  every_open ▸ claim (coverage := every.base.scope) kernel_rfl% every_fails

/-! ## nested.spock::not_after_two -/

def two : BranchContext := branched% "nested.json" "not_after_two"

theorem two_bound : BoundW nested "not_after_two" two.base.scope two := ⟨kernel_rfl%, rfl⟩

theorem two_said : said nested "not_after_two" = [
    (⟨2, 0⟩, .possiblyNext (.possiblyNext (.atom "State::road")))] := kernel_rfl%

def twoStates : Tree := tree% "nested_not_after_two.cert.json"

def twoShown : Failing := failing% "nested_not_after_two.cert.json" "2.0"

/-- Two steps from Home lead to Home or to Town. -/
theorem two_fails : ViolationW nested "not_after_two" two.base.scope ⟨2, 0⟩ twoShown :=
  fails% two_bound twoStates (states% two_bound twoStates) (marks% "nested_not_after_two.cert.json" "2.0")

theorem two_shown : twoShown = .start (phase 0) := kernel_rfl%

theorem two_open : pendingOf nested "not_after_two" (.refuted ⟨2, 0⟩ twoShown) = [] := kernel_rfl%

theorem two_claim : Claim nested "not_after_two" (.Projected ("expect", 3) []) [] none [] []
    (askedOf nested "not_after_two") [] [⟨2, 0⟩] (.refuted ⟨2, 0⟩ twoShown) :=
  two_open ▸ claim (coverage := two.base.scope) kernel_rfl% two_fails

end F0.V11.BranchNested

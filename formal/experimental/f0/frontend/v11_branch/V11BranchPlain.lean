import V11BranchHelp
import V11TemporalQuote

/-!
# Every plain operator, where it holds and where it fails

The models of `controls/plain.spock`, one for each operator and outcome. `just engine` asks the Rust engine for the same
verdicts. Then those of `controls/mixed.spock`, with properties that the older readers judge in the same model.
-/

namespace F0.V11.BranchPlain
open BranchStatementV11 BranchHelp
set_option Elab.async false
set_option maxRecDepth 65536

def plain : Surface.Graph := inputGraph% "plain.json"
def mixed : Surface.Graph := inputGraph% "mixed.json"

/-! ## plain.spock::open_road -/

def road : BranchContext := branched% "plain.json" "open_road"

theorem road_bound : BoundB plain "open_road" road.base.scope road := ⟨kernel_rfl%, rfl⟩

theorem road_said : said plain "open_road" = [
    (⟨5, 0⟩, .possibly (.atom "State::town")),
    (⟨5, 1⟩, .alwaysBranch (.not (.atom "State::lost"))),
    (⟨5, 2⟩, .potentiallyAlways (.not (.atom "State::town"))),
    (⟨5, 3⟩, .possiblyNext (.atom "State::road")),
    (⟨5, 4⟩, .possibly (.atom "State::home")),
    (⟨5, 5⟩, .not (.possibly (.atom "State::lost"))),
    (⟨5, 6⟩, .implies (.atom "State::home") (.and (.possibly (.atom "State::town")) (.possibly (.atom "State::ring")))),
    (⟨5, 7⟩, .or (.inevitably (.atom "State::town")) (.potentiallyAlways (.not (.atom "State::town")))),
    (⟨5, 8⟩, .and (.alwaysBranch (.not (.atom "State::lost"))) (.possibly (.atom "State::road")))] := kernel_rfl%

def roadStates : Tree := tree% "plain_open_road.cert.json"

/-- Four operators and their combinations. The last one is written with `always`. -/
theorem road_holds : SafeB plain "open_road" road.base.scope [] [] [⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨5, 7⟩, ⟨5, 8⟩] :=
  and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      (and% road_bound roadStates
      ((safeB_nil road_bound).mpr (states% road_bound roadStates))
      (marks% "plain_open_road.cert.json" "5.8"))
      (marks% "plain_open_road.cert.json" "5.7"))
      (marks% "plain_open_road.cert.json" "5.6"))
      (marks% "plain_open_road.cert.json" "5.5"))
      (marks% "plain_open_road.cert.json" "5.4"))
      (marks% "plain_open_road.cert.json" "5.3"))
      (marks% "plain_open_road.cert.json" "5.2"))
      (marks% "plain_open_road.cert.json" "5.1"))
      (marks% "plain_open_road.cert.json" "5.0")

theorem road_open : pendingOf plain "open_road" (.holds [] [] [⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨5, 7⟩, ⟨5, 8⟩]) = [] := kernel_rfl%

theorem road_claim : Claim plain "open_road" .Full [] none [] [] (askedOf plain "open_road") []
    [⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨5, 7⟩, ⟨5, 8⟩] (.holds [] [] [⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨5, 7⟩, ⟨5, 8⟩]) :=
  road_open ▸ claim (coverage := road.base.scope) kernel_rfl% road_holds

/-! ## plain.spock::not_possible -/

def lost : BranchContext := branched% "plain.json" "not_possible"

theorem lost_bound : BoundB plain "not_possible" lost.base.scope lost := ⟨kernel_rfl%, rfl⟩

theorem lost_said : said plain "not_possible" = [
    (⟨5, 0⟩, .possibly (.atom "State::lost"))] := kernel_rfl%

def lostStates : Tree := tree% "plain_not_possible.cert.json"

def lostShown : Failing := failing% "plain_not_possible.cert.json" "5.0"

/-- No step goes to Lost. A start is all there is to show. -/
theorem lost_fails : ViolationB plain "not_possible" lost.base.scope ⟨5, 0⟩ lostShown :=
  fails% lost_bound lostStates (states% lost_bound lostStates) (marks% "plain_not_possible.cert.json" "5.0")

theorem lost_shown : lostShown = .start (phase 0) := kernel_rfl%

theorem lost_open : pendingOf plain "not_possible" (.refuted ⟨5, 0⟩ lostShown) = [] := kernel_rfl%

theorem lost_claim : Claim plain "not_possible" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "not_possible") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ lostShown) :=
  lost_open ▸ claim (coverage := lost.base.scope) kernel_rfl% lost_fails

/-! ## plain.spock::not_always -/

def never : BranchContext := branched% "plain.json" "not_always"

theorem never_bound : BoundB plain "not_always" never.base.scope never := ⟨kernel_rfl%, rfl⟩

theorem never_said : said plain "not_always" = [
    (⟨5, 0⟩, .alwaysBranch (.not (.atom "State::town")))] := kernel_rfl%

def neverStates : Tree := tree% "plain_not_always.cert.json"

def neverShown : Failing := failing% "plain_not_always.cert.json" "5.0"

/-- Home, Road, Town, with the last state first. -/
theorem never_fails : ViolationB plain "not_always" never.base.scope ⟨5, 0⟩ neverShown :=
  fails% never_bound neverStates (states% never_bound neverStates) (marks% "plain_not_always.cert.json" "5.0")

theorem never_shown : neverShown = .path [phase 3, phase 2, phase 0] := kernel_rfl%

theorem never_open : pendingOf plain "not_always" (.refuted ⟨5, 0⟩ neverShown) = [] := kernel_rfl%

theorem never_claim : Claim plain "not_always" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "not_always") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ neverShown) :=
  never_open ▸ claim (coverage := never.base.scope) kernel_rfl% never_fails

/-! ## plain.spock::not_inevitable -/

def ring : BranchContext := branched% "plain.json" "not_inevitable"

theorem ring_bound : BoundB plain "not_inevitable" ring.base.scope ring := ⟨kernel_rfl%, rfl⟩

theorem ring_said : said plain "not_inevitable" = [
    (⟨5, 0⟩, .inevitably (.atom "State::town"))] := kernel_rfl%

def ringStates : Tree := tree% "plain_not_inevitable.cert.json"

def ringShown : Failing := failing% "plain_not_inevitable.cert.json" "5.0"

/-- Home and Ring by turns. -/
theorem ring_fails : ViolationB plain "not_inevitable" ring.base.scope ⟨5, 0⟩ ringShown :=
  fails% ring_bound ringStates (states% ring_bound ringStates) (marks% "plain_not_inevitable.cert.json" "5.0")

theorem ring_shown : ringShown = .run ⟨[], phase 0, [phase 1]⟩ := kernel_rfl%

theorem ring_open : pendingOf plain "not_inevitable" (.refuted ⟨5, 0⟩ ringShown) = [] := kernel_rfl%

theorem ring_claim : Claim plain "not_inevitable" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "not_inevitable") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ ringShown) :=
  ring_open ▸ claim (coverage := ring.base.scope) kernel_rfl% ring_fails

/-! ## plain.spock::not_next -/

def next : BranchContext := branched% "plain.json" "not_next"

theorem next_bound : BoundB plain "not_next" next.base.scope next := ⟨kernel_rfl%, rfl⟩

theorem next_said : said plain "not_next" = [
    (⟨5, 0⟩, .possiblyNext (.atom "State::home"))] := kernel_rfl%

def nextStates : Tree := tree% "plain_not_next.cert.json"

def nextShown : Failing := failing% "plain_not_next.cert.json" "5.0"

/-- Home comes back after two steps, which is not the next one. -/
theorem next_fails : ViolationB plain "not_next" next.base.scope ⟨5, 0⟩ nextShown :=
  fails% next_bound nextStates (states% next_bound nextStates) (marks% "plain_not_next.cert.json" "5.0")

theorem next_shown : nextShown = .start (phase 0) := kernel_rfl%

theorem next_open : pendingOf plain "not_next" (.refuted ⟨5, 0⟩ nextShown) = [] := kernel_rfl%

theorem next_claim : Claim plain "not_next" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "not_next") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ nextShown) :=
  next_open ▸ claim (coverage := next.base.scope) kernel_rfl% next_fails

/-! ## plain.spock::not_both -/

def both : BranchContext := branched% "plain.json" "not_both"

theorem both_bound : BoundB plain "not_both" both.base.scope both := ⟨kernel_rfl%, rfl⟩

theorem both_said : said plain "not_both" = [
    (⟨5, 0⟩, .and (.possibly (.atom "State::ring")) (.inevitably (.atom "State::town")))] := kernel_rfl%

def bothStates : Tree := tree% "plain_not_both.cert.json"

def bothShown : Failing := failing% "plain_not_both.cert.json" "5.0"

/-- The first half is true and the second is not. -/
theorem both_fails : ViolationB plain "not_both" both.base.scope ⟨5, 0⟩ bothShown :=
  fails% both_bound bothStates (states% both_bound bothStates) (marks% "plain_not_both.cert.json" "5.0")

theorem both_shown : bothShown = .start (phase 0) := kernel_rfl%

theorem both_open : pendingOf plain "not_both" (.refuted ⟨5, 0⟩ bothShown) = [] := kernel_rfl%

theorem both_claim : Claim plain "not_both" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "not_both") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ bothShown) :=
  both_open ▸ claim (coverage := both.base.scope) kernel_rfl% both_fails

/-! ## plain.spock::no_ring -/

def plainly : BranchContext := branched% "plain.json" "no_ring"

theorem plainly_bound : BoundB plain "no_ring" plainly.base.scope plainly := ⟨kernel_rfl%, rfl⟩

theorem plainly_said : said plain "no_ring" = [
    (⟨5, 0⟩, .inevitably (.atom "State::town"))] := kernel_rfl%

def plainlyStates : Tree := tree% "plain_no_ring.cert.json"

/-- A step of `next` stays at Road, and no run does. -/
theorem plainly_holds : SafeB plain "no_ring" plainly.base.scope [] [] [⟨5, 0⟩] :=
  and% plainly_bound plainlyStates
      ((safeB_nil plainly_bound).mpr (states% plainly_bound plainlyStates))
      (marks% "plain_no_ring.cert.json" "5.0")

theorem plainly_open : pendingOf plain "no_ring" (.holds [] [] [⟨5, 0⟩]) = [] := kernel_rfl%

theorem plainly_claim : Claim plain "no_ring" .Full [] none [] [] (askedOf plain "no_ring") []
    [⟨5, 0⟩] (.holds [] [] [⟨5, 0⟩]) :=
  plainly_open ▸ claim (coverage := plainly.base.scope) kernel_rfl% plainly_holds

/-! ## plain.spock::no_way_to_stay -/

def leave : BranchContext := branched% "plain.json" "no_way_to_stay"

theorem leave_bound : BoundB plain "no_way_to_stay" leave.base.scope leave := ⟨kernel_rfl%, rfl⟩

theorem leave_said : said plain "no_way_to_stay" = [
    (⟨5, 0⟩, .potentiallyAlways (.not (.atom "State::town")))] := kernel_rfl%

def leaveStates : Tree := tree% "plain_no_way_to_stay.cert.json"

def leaveShown : Failing := failing% "plain_no_way_to_stay.cert.json" "5.0"

/-- The opposite of the one before. -/
theorem leave_fails : ViolationB plain "no_way_to_stay" leave.base.scope ⟨5, 0⟩ leaveShown :=
  fails% leave_bound leaveStates (states% leave_bound leaveStates) (marks% "plain_no_way_to_stay.cert.json" "5.0")

theorem leave_shown : leaveShown = .start (phase 0) := kernel_rfl%

theorem leave_open : pendingOf plain "no_way_to_stay" (.refuted ⟨5, 0⟩ leaveShown) = [] := kernel_rfl%

theorem leave_claim : Claim plain "no_way_to_stay" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "no_way_to_stay") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ leaveShown) :=
  leave_open ▸ claim (coverage := leave.base.scope) kernel_rfl% leave_fails

/-! ## plain.spock::dead_end -/

def dead : BranchContext := branched% "plain.json" "dead_end"

theorem dead_bound : BoundB plain "dead_end" dead.base.scope dead := ⟨kernel_rfl%, rfl⟩

theorem dead_said : said plain "dead_end" = [
    (⟨5, 0⟩, .inevitably (.atom "State::town"))] := kernel_rfl%

def deadStates : Tree := tree% "plain_dead_end.cert.json"

def deadShown : Failing := failing% "plain_dead_end.cert.json" "5.0"

/-- Nothing leaves Road, so a run stays there. -/
theorem dead_fails : ViolationB plain "dead_end" dead.base.scope ⟨5, 0⟩ deadShown :=
  fails% dead_bound deadStates (states% dead_bound deadStates) (marks% "plain_dead_end.cert.json" "5.0")

theorem dead_shown : deadShown = .run ⟨[phase 0], phase 2, []⟩ := kernel_rfl%

theorem dead_open : pendingOf plain "dead_end" (.refuted ⟨5, 0⟩ deadShown) = [] := kernel_rfl%

theorem dead_claim : Claim plain "dead_end" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "dead_end") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ deadShown) :=
  dead_open ▸ claim (coverage := dead.base.scope) kernel_rfl% dead_fails

/-! ## plain.spock::dead_end_stays -/

def stay : BranchContext := branched% "plain.json" "dead_end_stays"

theorem stay_bound : BoundB plain "dead_end_stays" stay.base.scope stay := ⟨kernel_rfl%, rfl⟩

theorem stay_said : said plain "dead_end_stays" = [
    (⟨5, 0⟩, .potentiallyAlways (.not (.atom "State::town")))] := kernel_rfl%

def stayStates : Tree := tree% "plain_dead_end_stays.cert.json"

/-- The same run, where it is what the source asks for. -/
theorem stay_holds : SafeB plain "dead_end_stays" stay.base.scope [] [] [⟨5, 0⟩] :=
  and% stay_bound stayStates
      ((safeB_nil stay_bound).mpr (states% stay_bound stayStates))
      (marks% "plain_dead_end_stays.cert.json" "5.0")

theorem stay_open : pendingOf plain "dead_end_stays" (.holds [] [] [⟨5, 0⟩]) = [] := kernel_rfl%

theorem stay_claim : Claim plain "dead_end_stays" .Full [] none [] [] (askedOf plain "dead_end_stays") []
    [⟨5, 0⟩] (.holds [] [] [⟨5, 0⟩]) :=
  stay_open ▸ claim (coverage := stay.base.scope) kernel_rfl% stay_holds

/-! ## plain.spock::two_starts -/

def two : BranchContext := branched% "plain.json" "two_starts"

theorem two_bound : BoundB plain "two_starts" two.base.scope two := ⟨kernel_rfl%, rfl⟩

theorem two_said : said plain "two_starts" = [
    (⟨5, 0⟩, .inevitably (.atom "State::town")),
    (⟨5, 1⟩, .possibly (.atom "State::town"))] := kernel_rfl%

def twoStates : Tree := tree% "plain_two_starts.cert.json"

/-- Both are true at Home and at Town. -/
theorem two_holds : SafeB plain "two_starts" two.base.scope [] [] [⟨5, 0⟩, ⟨5, 1⟩] :=
  and% two_bound twoStates
      (and% two_bound twoStates
      ((safeB_nil two_bound).mpr (states% two_bound twoStates))
      (marks% "plain_two_starts.cert.json" "5.1"))
      (marks% "plain_two_starts.cert.json" "5.0")

theorem two_open : pendingOf plain "two_starts" (.holds [] [] [⟨5, 0⟩, ⟨5, 1⟩]) = [] := kernel_rfl%

theorem two_claim : Claim plain "two_starts" .Full [] none [] [] (askedOf plain "two_starts") []
    [⟨5, 0⟩, ⟨5, 1⟩] (.holds [] [] [⟨5, 0⟩, ⟨5, 1⟩]) :=
  two_open ▸ claim (coverage := two.base.scope) kernel_rfl% two_holds

/-! ## plain.spock::one_start_fails -/

def one : BranchContext := branched% "plain.json" "one_start_fails"

theorem one_bound : BoundB plain "one_start_fails" one.base.scope one := ⟨kernel_rfl%, rfl⟩

theorem one_said : said plain "one_start_fails" = [
    (⟨5, 0⟩, .possibly (.atom "State::home"))] := kernel_rfl%

def oneStates : Tree := tree% "plain_one_start_fails.cert.json"

def oneShown : Failing := failing% "plain_one_start_fails.cert.json" "5.0"

/-- True at Home, and false at the other start. -/
theorem one_fails : ViolationB plain "one_start_fails" one.base.scope ⟨5, 0⟩ oneShown :=
  fails% one_bound oneStates (states% one_bound oneStates) (marks% "plain_one_start_fails.cert.json" "5.0")

theorem one_shown : oneShown = .start (phase 3) := kernel_rfl%

theorem one_open : pendingOf plain "one_start_fails" (.refuted ⟨5, 0⟩ oneShown) = [] := kernel_rfl%

theorem one_claim : Claim plain "one_start_fails" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "one_start_fails") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ oneShown) :=
  one_open ▸ claim (coverage := one.base.scope) kernel_rfl% one_fails

/-! ## plain.spock::no_other_town -/

def other : BranchContext := branched% "plain.json" "no_other_town"

theorem other_bound : BoundB plain "no_other_town" other.base.scope other := ⟨kernel_rfl%, rfl⟩

theorem other_said : said plain "no_other_town" = [
    (⟨5, 0⟩, .possiblyNext (.atom "State::town"))] := kernel_rfl%

def otherStates : Tree := tree% "plain_no_other_town.cert.json"

def otherShown : Failing := failing% "plain_no_other_town.cert.json" "5.0"

/-- Home is one step short of it. -/
theorem other_fails : ViolationB plain "no_other_town" other.base.scope ⟨5, 0⟩ otherShown :=
  fails% other_bound otherStates (states% other_bound otherStates) (marks% "plain_no_other_town.cert.json" "5.0")

theorem other_shown : otherShown = .start (phase 0) := kernel_rfl%

theorem other_open : pendingOf plain "no_other_town" (.refuted ⟨5, 0⟩ otherShown) = [] := kernel_rfl%

theorem other_claim : Claim plain "no_other_town" (.Projected ("expect", 6) []) [] none [] []
    (askedOf plain "no_other_town") [] [⟨5, 0⟩] (.refuted ⟨5, 0⟩ otherShown) :=
  other_open ▸ claim (coverage := other.base.scope) kernel_rfl% other_fails

/-! ## mixed.spock::all_three -/

def all : BranchContext := branched% "mixed.json" "all_three"

theorem all_bound : BoundB mixed "all_three" all.base.scope all := ⟨kernel_rfl%, rfl⟩

def allStates : Tree := tree% "mixed_all_three.cert.json"

theorem all_starts : all.base.starts.all allStates.has = true := kernel_rfl%
theorem all_steps : Clean all.base allStates allStates := show clean _ _ _ = true from kernel_rfl%

/-- The oldest one, by its own rule, and then the one about the past. -/
theorem all_older : SafeP mixed "all_three" all.base.scope [⟨3, 0⟩] [⟨3, 1⟩] :=
  holdsP (x := kept% "mixed_all_three.cert.json" "3.1") (boundP_of_boundB all_bound)
    ((safeP_nil (boundP_of_boundB all_bound)).mpr
      (holdsT (p := proof% "mixed_all_three.cert.json" "3.0") (boundT_of_boundP (boundP_of_boundB all_bound))
        (safeT_of_safeP (states% all_bound allStates)) all_starts all_steps kernel_rfl%))
    all_starts all_steps kernel_rfl%

/-- **One property of each reader, in one claim.** -/
theorem all_holds : SafeB mixed "all_three" all.base.scope [⟨3, 0⟩] [⟨3, 1⟩] [⟨3, 2⟩] :=
  and% all_bound allStates ((safeB_nil all_bound).mpr all_older) (marks% "mixed_all_three.cert.json" "3.2")

theorem all_open : pendingOf mixed "all_three" (.holds [⟨3, 0⟩] [⟨3, 1⟩] [⟨3, 2⟩]) = [] := kernel_rfl%

theorem all_claim : Claim mixed "all_three" .Full [] none [] [] (askedOf mixed "all_three") [(⟨3, 1⟩, .past)] [⟨3, 2⟩]
    (.holds [⟨3, 0⟩] [⟨3, 1⟩] [⟨3, 2⟩]) :=
  all_open ▸ claim (coverage := all.base.scope) kernel_rfl% all_holds

/-! ## mixed.spock::last_fails -/

def last : BranchContext := branched% "mixed.json" "last_fails"

theorem last_bound : BoundB mixed "last_fails" last.base.scope last := ⟨kernel_rfl%, rfl⟩

def lastShown : Failing := failing% "mixed_last_fails.cert.json" "3.1"

/-- An appeal after each refusal. -/
theorem last_fails : ViolationB mixed "last_fails" last.base.scope ⟨3, 1⟩ lastShown :=
  fails% last_bound (tree% "mixed_last_fails.cert.json") (states% last_bound (tree% "mixed_last_fails.cert.json"))
    (marks% "mixed_last_fails.cert.json" "3.1")

theorem last_open : pendingOf mixed "last_fails" (.refuted ⟨3, 1⟩ lastShown) = [] := kernel_rfl%

/-- The other property stays open, and so does its setting. -/
theorem last_claim : Claim mixed "last_fails" (.Projected ("properties", 3) [("expect", 4)]) [] none [] []
    (askedOf mixed "last_fails") [] [⟨3, 1⟩] (.refuted ⟨3, 1⟩ lastShown) :=
  last_open ▸ claim (coverage := last.base.scope) kernel_rfl% last_fails

/-! ## mixed.spock::one_open -/

def part : BranchContext := branched% "mixed.json" "one_open"

theorem part_bound : BoundB mixed "one_open" part.base.scope part := ⟨kernel_rfl%, rfl⟩

/-- **An operator inside another one is not read**, so no claim is about `always_can`. -/
theorem part_unread : part.judged.map (·.at_) = [⟨3, 1⟩] ∧
    (∀ scope ks ps bs, ⟨3, 2⟩ ∈ bs → ¬ SafeB mixed "one_open" scope ks ps bs) ∧
      ∀ scope e, ¬ ViolationB mixed "one_open" scope ⟨3, 2⟩ e :=
  ⟨kernel_rfl%, unbranched part_bound.1 (by decide +kernel)⟩

theorem part_holds : SafeB mixed "one_open" part.base.scope [] [] [⟨3, 1⟩] :=
  and% part_bound (tree% "mixed_one_open.cert.json")
    ((safeB_nil part_bound).mpr (states% part_bound (tree% "mixed_one_open.cert.json")))
    (marks% "mixed_one_open.cert.json" "3.1")

theorem part_open : pendingOf mixed "one_open" (.holds [] [] [⟨3, 1⟩]) = [] := kernel_rfl%

/-- So the setting stays an omission, and the claim is not full. -/
theorem part_claim : Claim mixed "one_open" (.Projected ("properties", 3) []) [] none [] [] (askedOf mixed "one_open") []
    [⟨3, 1⟩] (.holds [] [] [⟨3, 1⟩]) :=
  part_open ▸ claim (coverage := part.base.scope) kernel_rfl% part_holds

end F0.V11.BranchPlain

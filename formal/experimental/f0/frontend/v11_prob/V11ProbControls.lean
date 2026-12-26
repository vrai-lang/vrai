import V11ProbTargets

/-!
# Models, certificates and forms that decide what the check is worth

The first part has the models of `controls/chances.spock`, one for each thing that decides an answer. The second changes one thing of
a certificate that passes, and the kernel refuses it. The third has the models of `controls/refused.spock`, which have no meaning
here, as the engine has none for them.

`run.py` compiles this, and `controls.py` has the controls that change the sources, the reader and the rules.
-/

namespace F0.V11.ProbControls
open ProbStatementV11 ProbHelp
open BranchHelp (askedOf)
set_option Elab.async false
set_option maxRecDepth 65536

def chances : Surface.Graph := inputGraph% "chances.json"
def refused : Surface.Graph := inputGraph% "refused.json"

def waiting : V := .con 0 [.con 0 []]
def trapped : V := .con 0 [.con 3 []]
def there : V := .con 0 [.con 2 []]

/-! ## one_draw -/

def draw : ProbContext := questioned% "chances.json" "one_draw"

theorem draw_bound : BoundQ chances "one_draw" draw.base.scope draw := ⟨kernel_rfl%, rfl⟩

theorem draw_asks : asks chances "one_draw" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def drawStates : Tree := tree% "chances_one_draw.cert.json"

theorem draw_safe : SafeQ chances "one_draw" draw.base.scope [] := safe% draw_bound drawStates

/-- One choice with two outcomes. -/
theorem draw_holds : SafeQ chances "one_draw" draw.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% draw_bound drawStates (yes% draw_bound drawStates (yes% draw_bound drawStates draw_safe
    (odds% "chances_one_draw.cert.json" "2.2"))
    (odds% "chances_one_draw.cert.json" "2.1"))
    (odds% "chances_one_draw.cert.json" "2.0")

/-! ## other_forms -/

def forms : ProbContext := questioned% "chances.json" "other_forms"

theorem forms_bound : BoundQ chances "other_forms" forms.base.scope forms := ⟨kernel_rfl%, rfl⟩

theorem forms_asks : asks chances "other_forms" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .almostSurely, "inline")] := kernel_rfl%

def formsStates : Tree := tree% "chances_other_forms.cert.json"

theorem forms_safe : SafeQ chances "other_forms" forms.base.scope [] := safe% forms_bound formsStates

/-- A question by another name, and a goal that is written in place. -/
theorem forms_holds : SafeQ chances "other_forms" forms.base.scope [⟨2, 0⟩, ⟨2, 1⟩] :=
  yes% forms_bound formsStates (yes% forms_bound formsStates forms_safe
    (odds% "chances_other_forms.cert.json" "2.1"))
    (odds% "chances_other_forms.cert.json" "2.0")

/-! ## two_arms_surely -/

def twoSurely : ProbContext := questioned% "chances.json" "two_arms_surely"

theorem twoSurely_bound : BoundQ chances "two_arms_surely" twoSurely.base.scope twoSurely := ⟨kernel_rfl%, rfl⟩

theorem twoSurely_asks : asks chances "two_arms_surely" = [
    (⟨2, 0⟩, .almostSurely, "State::goal")] := kernel_rfl%

def twoSurelyStates : Tree := tree% "chances_two_arms_surely.cert.json"

theorem twoSurely_safe : SafeQ chances "two_arms_surely" twoSurely.base.scope [] := safe% twoSurely_bound twoSurelyStates

/-- The scheduler takes the second choice forever. -/
theorem twoSurely_fails : ViolationQ chances "two_arms_surely" twoSurely.base.scope ⟨2, 0⟩ waiting :=
  no% twoSurely_bound twoSurelyStates twoSurely_safe (odds% "chances_two_arms_surely.cert.json" "2.0")

/-! ## two_arms_all -/

def twoAll : ProbContext := questioned% "chances.json" "two_arms_all"

theorem twoAll_bound : BoundQ chances "two_arms_all" twoAll.base.scope twoAll := ⟨kernel_rfl%, rfl⟩

theorem twoAll_asks : asks chances "two_arms_all" = [
    (⟨2, 0⟩, .positivelyAll, "State::goal")] := kernel_rfl%

def twoAllStates : Tree := tree% "chances_two_arms_all.cert.json"

theorem twoAll_safe : SafeQ chances "two_arms_all" twoAll.base.scope [] := safe% twoAll_bound twoAllStates

/-- So there is no chance at all under that scheduler. -/
theorem twoAll_fails : ViolationQ chances "two_arms_all" twoAll.base.scope ⟨2, 0⟩ waiting :=
  no% twoAll_bound twoAllStates twoAll_safe (odds% "chances_two_arms_all.cert.json" "2.0")

/-! ## two_arms_some -/

def twoSome : ProbContext := questioned% "chances.json" "two_arms_some"

theorem twoSome_bound : BoundQ chances "two_arms_some" twoSome.base.scope twoSome := ⟨kernel_rfl%, rfl⟩

theorem twoSome_asks : asks chances "two_arms_some" = [
    (⟨2, 0⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def twoSomeStates : Tree := tree% "chances_two_arms_some.cert.json"

theorem twoSome_safe : SafeQ chances "two_arms_some" twoSome.base.scope [] := safe% twoSome_bound twoSomeStates

/-- And another one gets there at once. -/
theorem twoSome_holds : SafeQ chances "two_arms_some" twoSome.base.scope [⟨2, 0⟩] :=
  yes% twoSome_bound twoSomeStates twoSome_safe
    (odds% "chances_two_arms_some.cert.json" "2.0")

/-! ## same_outcome_twice -/

def die : ProbContext := questioned% "chances.json" "same_outcome_twice"

theorem die_bound : BoundQ chances "same_outcome_twice" die.base.scope die := ⟨kernel_rfl%, rfl⟩

theorem die_asks : asks chances "same_outcome_twice" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def dieStates : Tree := tree% "chances_same_outcome_twice.cert.json"

theorem die_safe : SafeQ chances "same_outcome_twice" die.base.scope [] := safe% die_bound dieStates

/-- An outcome that is listed twice has two chances. -/
theorem die_holds : SafeQ chances "same_outcome_twice" die.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% die_bound dieStates (yes% die_bound dieStates (yes% die_bound dieStates die_safe
    (odds% "chances_same_outcome_twice.cert.json" "2.2"))
    (odds% "chances_same_outcome_twice.cert.json" "2.1"))
    (odds% "chances_same_outcome_twice.cert.json" "2.0")

/-! ## turns -/

def turns : ProbContext := questioned% "chances.json" "turns"

theorem turns_bound : BoundQ chances "turns" turns.base.scope turns := ⟨kernel_rfl%, rfl⟩

theorem turns_asks : asks chances "turns" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def turnsStates : Tree := tree% "chances_turns.cert.json"

theorem turns_safe : SafeQ chances "turns" turns.base.scope [] := safe% turns_bound turnsStates

/-- The way back to Start passes a state without a draw. -/
theorem turns_holds : SafeQ chances "turns" turns.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% turns_bound turnsStates (yes% turns_bound turnsStates (yes% turns_bound turnsStates turns_safe
    (odds% "chances_turns.cert.json" "2.2"))
    (odds% "chances_turns.cert.json" "2.1"))
    (odds% "chances_turns.cert.json" "2.0")

/-! ## may_trap -/

def trap : ProbContext := questioned% "chances.json" "may_trap"

theorem trap_bound : BoundQ chances "may_trap" trap.base.scope trap := ⟨kernel_rfl%, rfl⟩

theorem trap_asks : asks chances "may_trap" = [
    (⟨2, 0⟩, .positivelyAll, "State::goal"),
    (⟨2, 1⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def trapStates : Tree := tree% "chances_may_trap.cert.json"

theorem trap_safe : SafeQ chances "may_trap" trap.base.scope [] := safe% trap_bound trapStates

/-- There is a chance under every scheduler. -/
theorem trap_holds : SafeQ chances "may_trap" trap.base.scope [⟨2, 0⟩, ⟨2, 1⟩] :=
  yes% trap_bound trapStates (yes% trap_bound trapStates trap_safe
    (odds% "chances_may_trap.cert.json" "2.1"))
    (odds% "chances_may_trap.cert.json" "2.0")

/-! ## may_trap_surely -/

def trapSurely : ProbContext := questioned% "chances.json" "may_trap_surely"

theorem trapSurely_bound : BoundQ chances "may_trap_surely" trapSurely.base.scope trapSurely := ⟨kernel_rfl%, rfl⟩

theorem trapSurely_asks : asks chances "may_trap_surely" = [
    (⟨2, 0⟩, .almostSurely, "State::goal")] := kernel_rfl%

def trapSurelyStates : Tree := tree% "chances_may_trap_surely.cert.json"

theorem trapSurely_safe : SafeQ chances "may_trap_surely" trapSurely.base.scope [] := safe% trapSurely_bound trapSurelyStates

/-- And one to end where nothing leads out. The state then stays as it is. -/
theorem trapSurely_fails : ViolationQ chances "may_trap_surely" trapSurely.base.scope ⟨2, 0⟩ waiting :=
  no% trapSurely_bound trapSurelyStates trapSurely_safe (odds% "chances_may_trap_surely.cert.json" "2.0")

/-! ## goal_before_trap -/

def first : ProbContext := questioned% "chances.json" "goal_before_trap"

theorem first_bound : BoundQ chances "goal_before_trap" first.base.scope first := ⟨kernel_rfl%, rfl⟩

theorem first_asks : asks chances "goal_before_trap" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def firstStates : Tree := tree% "chances_goal_before_trap.cert.json"

theorem first_safe : SafeQ chances "goal_before_trap" first.base.scope [] := safe% first_bound firstStates

/-- What comes after the goal does not matter. -/
theorem first_holds : SafeQ chances "goal_before_trap" first.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% first_bound firstStates (yes% first_bound firstStates (yes% first_bound firstStates first_safe
    (odds% "chances_goal_before_trap.cert.json" "2.2"))
    (odds% "chances_goal_before_trap.cert.json" "2.1"))
    (odds% "chances_goal_before_trap.cert.json" "2.0")

/-! ## nothing_to_draw -/

def nothing : ProbContext := questioned% "chances.json" "nothing_to_draw"

theorem nothing_bound : BoundQ chances "nothing_to_draw" nothing.base.scope nothing := ⟨kernel_rfl%, rfl⟩

theorem nothing_asks : asks chances "nothing_to_draw" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def nothingStates : Tree := tree% "chances_nothing_to_draw.cert.json"

theorem nothing_safe : SafeQ chances "nothing_to_draw" nothing.base.scope [] := safe% nothing_bound nothingStates

/-- A draw from an empty set is no choice, so no scheduler can take it. -/
theorem nothing_holds : SafeQ chances "nothing_to_draw" nothing.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% nothing_bound nothingStates (yes% nothing_bound nothingStates (yes% nothing_bound nothingStates nothing_safe
    (odds% "chances_nothing_to_draw.cert.json" "2.2"))
    (odds% "chances_nothing_to_draw.cert.json" "2.1"))
    (odds% "chances_nothing_to_draw.cert.json" "2.0")

/-! ## already_there -/

def already : ProbContext := questioned% "chances.json" "already_there"

theorem already_bound : BoundQ chances "already_there" already.base.scope already := ⟨kernel_rfl%, rfl⟩

theorem already_asks : asks chances "already_there" = [
    (⟨2, 0⟩, .almostSurely, "State::goal"),
    (⟨2, 1⟩, .positivelyAll, "State::goal"),
    (⟨2, 2⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def alreadyStates : Tree := tree% "chances_already_there.cert.json"

theorem already_safe : SafeQ chances "already_there" already.base.scope [] := safe% already_bound alreadyStates

/-- A goal that is true at the start counts. -/
theorem already_holds : SafeQ chances "already_there" already.base.scope [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩] :=
  yes% already_bound alreadyStates (yes% already_bound alreadyStates (yes% already_bound alreadyStates already_safe
    (odds% "chances_already_there.cert.json" "2.2"))
    (odds% "chances_already_there.cert.json" "2.1"))
    (odds% "chances_already_there.cert.json" "2.0")

/-! ## one_bad_start -/

def bad : ProbContext := questioned% "chances.json" "one_bad_start"

theorem bad_bound : BoundQ chances "one_bad_start" bad.base.scope bad := ⟨kernel_rfl%, rfl⟩

theorem bad_asks : asks chances "one_bad_start" = [
    (⟨2, 0⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def badStates : Tree := tree% "chances_one_bad_start.cert.json"

theorem bad_safe : SafeQ chances "one_bad_start" bad.base.scope [] := safe% bad_bound badStates

/-- From the other start the goal is reached almost surely. -/
theorem bad_fails : ViolationQ chances "one_bad_start" bad.base.scope ⟨2, 0⟩ trapped :=
  no% bad_bound badStates bad_safe (odds% "chances_one_bad_start.cert.json" "2.0")

/-! ## never_there -/

def never : ProbContext := questioned% "chances.json" "never_there"

theorem never_bound : BoundQ chances "never_there" never.base.scope never := ⟨kernel_rfl%, rfl⟩

theorem never_asks : asks chances "never_there" = [
    (⟨2, 0⟩, .positivelyExists, "State::goal")] := kernel_rfl%

def neverStates : Tree := tree% "chances_never_there.cert.json"

theorem never_safe : SafeQ chances "never_there" never.base.scope [] := safe% never_bound neverStates

/-- No path gets there. -/
theorem never_fails : ViolationQ chances "never_there" never.base.scope ⟨2, 0⟩ waiting :=
  no% never_bound neverStates never_safe (odds% "chances_never_there.cert.json" "2.0")

/-! ## The same steps and other choices -/

theorem same_steps : draw.base.edges waiting = [waiting, there] ∧ twoSurely.base.edges waiting = [there, waiting] ∧
    draw.base.choices waiting = [[waiting, there]] ∧ twoSurely.base.choices waiting = [[there], [waiting]] :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The arm that draws from nothing gives no choice, and the state where nothing is enabled has none. -/
theorem no_choice : nothing.base.choices waiting = [[waiting, there]] ∧ trapSurely.base.choices trapped = [] :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Certificates that are wrong -/

/-- A map from entries in the order of the states. `treeOf` is `partial`, so the kernel cannot run it. -/
def chain {α} : List (V × α) → Map α
  | [] => .leaf
  | (v, a) :: rest => .node .leaf v a (chain rest)

/-- The right numbers, written here. -/
theorem right : provesQ draw ⟨2, 0⟩ drawStates ⟨chain [(waiting, 1), (there, 0)], .leaf⟩ = true ∧
    failsQ trapSurely ⟨2, 0⟩ trapSurelyStates ⟨chain [(waiting, 1), (there, 0)], chain [(waiting, 1), (trapped, 0)]⟩ waiting = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-- **A state without a number must have a reason.** Each number that is missing makes the certificate wrong. -/
theorem missing : provesQ draw ⟨2, 0⟩ drawStates ⟨chain [(waiting, 1)], .leaf⟩ = false ∧
    provesQ draw ⟨2, 0⟩ drawStates ⟨chain [(there, 0)], .leaf⟩ = false ∧
    failsQ draw ⟨2, 0⟩ drawStates ⟨chain [(there, 0)], chain [(waiting, 0)]⟩ waiting = false ∧
    provesQ trapSurely ⟨2, 0⟩ trapSurelyStates ⟨chain [(waiting, 1), (there, 0)], chain [(trapped, 0)]⟩ = false ∧
    provesQ trapSurely ⟨2, 0⟩ trapSurelyStates ⟨chain [(waiting, 1), (there, 0)], .leaf⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **Numbers that do not go down lead nowhere.** -/
theorem level : provesQ draw ⟨2, 0⟩ drawStates ⟨chain [(waiting, 0), (there, 0)], .leaf⟩ = false ∧
    provesQ twoAll ⟨2, 0⟩ twoAllStates ⟨chain [(waiting, 1), (there, 0)], .leaf⟩ = false ∧
    provesQ trapSurely ⟨2, 0⟩ trapSurelyStates ⟨chain [(waiting, 1), (there, 0), (trapped, 2)], .leaf⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **A path to the goal is not a chance under every scheduler.** The numbers for `positively_exists` prove no other question. -/
theorem some_is_not_all : provesQ twoSome ⟨2, 0⟩ twoSomeStates ⟨.leaf, chain [(waiting, 1), (there, 0)]⟩ = true ∧
    provesQ twoAll ⟨2, 0⟩ twoAllStates ⟨.leaf, chain [(waiting, 1), (there, 0)]⟩ = false ∧
    provesQ twoSurely ⟨2, 0⟩ twoSurelyStates ⟨chain [(waiting, 1), (there, 0)], .leaf⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A way to the trap that passes the goal is none. -/
theorem past_the_goal : failsQ first ⟨2, 0⟩ firstStates ⟨chain [(waiting, 1), (there, 0)],
    chain [(waiting, 2), (there, 1), (trapped, 0)]⟩ waiting = false := kernel_rfl%

/-- A state that the list leaves out is noticed by the check of the states. -/
theorem all_states : clean draw.base (.node .leaf waiting .leaf) (.node .leaf waiting .leaf) = false := kernel_rfl%

/-- **Each start counts**, and a failure is shown at a start that has it. -/
theorem each_start : bad.base.starts = [waiting, trapped] ∧
    provesQ bad ⟨2, 0⟩ badStates (odds% "chances_one_bad_start.cert.json" "2.0") = false ∧
    failsQ bad ⟨2, 0⟩ badStates (odds% "chances_one_bad_start.cert.json" "2.0") waiting = false ∧
    failsQ twoAll ⟨2, 0⟩ twoAllStates (odds% "chances_two_arms_all.cert.json" "2.0") there = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A place without a question has no proof. -/
theorem other_place : provesQ draw ⟨2, 3⟩ drawStates (odds% "chances_one_draw.cert.json" "2.0") = false ∧
    provesQ draw ⟨1, 0⟩ drawStates (odds% "chances_one_draw.cert.json" "2.0") = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-- **No certificate proves a question whose answer is no**, whatever its numbers are. -/
theorem never_proved (x : Odds) : provesQ ProbTargets.refuse ⟨3, 0⟩ ProbTargets.refuseStates x = false ∧
    provesQ twoSurely ⟨2, 0⟩ twoSurelyStates x = false ∧ provesQ trapSurely ⟨2, 0⟩ trapSurelyStates x = false :=
  ⟨refusesQ ProbTargets.refuse_bound ProbTargets.refuse_safe kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
      ProbTargets.refuse_fails,
    refusesQ twoSurely_bound twoSurely_safe kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) twoSurely_fails,
    refusesQ trapSurely_bound trapSurely_safe kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) trapSurely_fails⟩

/-- **And none refutes the coin.** -/
theorem never_refuted (x : Odds) (v : V) : failsQ ProbTargets.coin ⟨3, 0⟩ ProbTargets.coinStates x v = false :=
  acceptsQ ProbTargets.coin_bound (safeP_of_safeQ ProbTargets.coin_safe) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) ProbTargets.coin_holds List.mem_cons_self

/-- The claim for the coin is none for the model with the refusal, under any description. -/
theorem not_both {scope ks ps rs pending asked ts bs qs} : ¬ Claim ProbTargets.delivery "scheduler_can_refuse" scope ks ps rs
    pending asked ts bs qs (.holds [⟨3, 0⟩]) :=
  fun h => claim_exclusive h List.mem_cons_self ProbTargets.refuse_claim

/-! ## Forms that are not read -/

/-- The model is read, none of its properties is judged here, and this one is unsupported in the older list. -/
def Open (m : String) : Prop :=
  (∃ c, readQ refused m = .ok c ∧ c.judged = []) ∧ (askedOf refused m).any (fun a => a.1 == ⟨2, 0⟩ && a.2.unread) = true

def picks : ProbContext := questioned% "refused.json" "picks"

/-- `any` is a choice of the scheduler, also where the states and the steps are those of the coin. -/
theorem picks_open : Open "picks" := ⟨⟨picks, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def plain : ProbContext := questioned% "refused.json" "nothing_random"

/-- Arms with one state each, and no draw in any of them. -/
theorem plain_open : Open "nothing_random" := ⟨⟨plain, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def beside : ProbContext := questioned% "refused.json" "picks_beside_a_draw"

/-- Such a choice inside of an arm, beside an arm that draws. -/
theorem beside_open : Open "picks_beside_a_draw" := ⟨⟨beside, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def branches : ProbContext := questioned% "refused.json" "draws_under_a_condition"

/-- A draw in a branch of the action. -/
theorem branches_open : Open "draws_under_a_condition" := ⟨⟨branches, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def start : ProbContext := questioned% "refused.json" "draws_at_the_start"

/-- A draw in `init`. -/
theorem start_open : Open "draws_at_the_start" := ⟨⟨start, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def mixed : ProbContext := questioned% "refused.json" "mixed_kinds"

/-- A property of another kind beside the question. -/
theorem mixed_open : Open "mixed_kinds" := ⟨⟨mixed, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def negated : ProbContext := questioned% "refused.json" "negated"

/-- A question that is not the whole property. -/
theorem negated_open : Open "negated" := ⟨⟨negated, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

def fair : ProbContext := questioned% "refused.json" "fair"

/-- A clause of fairness. -/
theorem fair_open : Open "fair" := ⟨⟨fair, kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩

/-- Under a constraint the older list has a reason of its own. -/
def constrained : ProbContext := questioned% "refused.json" "constrained"

theorem constrained_open : readQ refused "constrained" = .ok constrained ∧ constrained.judged = [] ∧
    askedOf refused "constrained" = [(⟨2, 0⟩, .constrained)] := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A model with a `view` is refused as a whole. -/
theorem viewed_refused : (match readQ refused "viewed" with | .ok _ => false | .error _ => true) = true := kernel_rfl%

/-- So nothing can be claimed of the question in either way. -/
theorem picks_never : (∀ scope qs, ⟨2, 0⟩ ∈ qs → ¬ SafeQ refused "picks" scope qs) ∧
    ∀ scope v, ¬ ViolationQ refused "picks" scope ⟨2, 0⟩ v :=
  unquestioned (c := picks) kernel_rfl% (by rw [show picks.judged = [] from kernel_rfl%]; simp)

end F0.V11.ProbControls

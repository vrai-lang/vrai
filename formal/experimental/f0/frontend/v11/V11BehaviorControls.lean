import V11BehaviorQuote
import CanonicalQuote
import BehaviorStatementV11

/-!
# Ways a verdict under one fairness could be wrong, misplaced or empty

Each is refuted for a model of `cases.spock`, `views.spock` or `round.spock` in `controls/behavior`, as `readB` reads
it. `controls/behavior/run.py` compiles this beside the exported graphs and what `V11BehaviorSearch` proposes, and
compares each model with the Rust engine. The lassos are written by hand.
-/

namespace F0.V11.BehaviorControls
open BehaviorStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "cases.json"
def views : Surface.Graph := inputGraph% "views.json"
def rounds : Surface.Graph := inputGraph% "round.json"

def bound : BehaviorContext := behavior% "cases.json" "bound"
def late : BehaviorContext := behavior% "cases.json" "late"
def shadowed : BehaviorContext := behavior% "cases.json" "shadowed"
def both : BehaviorContext := behavior% "cases.json" "both"
def split : BehaviorContext := behavior% "cases.json" "split"
def nothingModel : BehaviorContext := behavior% "cases.json" "nothing_model"
def nothingLeft : BehaviorContext := behavior% "cases.json" "nothing_left"
def nothingGoal : BehaviorContext := behavior% "cases.json" "nothing_goal"
def trapped : BehaviorContext := behavior% "cases.json" "trapped"
def pairs : BehaviorContext := behavior% "cases.json" "pairs"
def faultyDomain : BehaviorContext := behavior% "cases.json" "faulty_domain"
def constrained : BehaviorContext := behavior% "cases.json" "constrained"
def wrongStep : BehaviorContext := behavior% "cases.json" "wrong_step"
def stateFirst : BehaviorContext := behavior% "cases.json" "state_first"
def unasked : BehaviorContext := behavior% "cases.json" "unasked"
def viewed : BehaviorContext := behavior% "views.json" "viewed"
def viewedFirst : BehaviorContext := behavior% "views.json" "viewed_first"
def unviewed : BehaviorContext := behavior% "views.json" "unviewed"
def hidden : BehaviorContext := behavior% "views.json" "hidden"
def shown : BehaviorContext := behavior% "views.json" "shown"
def constant : BehaviorContext := behavior% "views.json" "constant"
def forged : BehaviorContext := behavior% "views.json" "forged"
def each : BehaviorContext := behavior% "views.json" "each"
def viewFaults : BehaviorContext := behavior% "views.json" "view_faults"
def viewFaultsAfter : BehaviorContext := behavior% "views.json" "view_faults_after"
def strays : BehaviorContext := behavior% "views.json" "strays"
def viewGaps : BehaviorContext := behavior% "views.json" "view_gaps"
def viewFaultsAside : BehaviorContext := behavior% "views.json" "view_faults_aside"
def mapped : BehaviorContext := behavior% "views.json" "mapped"
def mappedLate : BehaviorContext := behavior% "views.json" "mapped_late"
def goalFaults : BehaviorContext := behavior% "views.json" "goal_faults"
def goalGaps : BehaviorContext := behavior% "views.json" "goal_gaps"
def viewNamed : BehaviorContext := behavior% "views.json" "view_named"
def viewCaptures : BehaviorContext := behavior% "views.json" "view_captures"
def viewPair : BehaviorContext := behavior% "views.json" "view_pair"
def viewTwice : BehaviorContext := behavior% "views.json" "view_twice"
def viewLabel : BehaviorContext := behavior% "views.json" "view_label"
def round : BehaviorContext := behavior% "round.json" "round"

/-- The context is what the source reads as, under the scope of its states. -/
abbrev Bound (g : Surface.Graph) (m : String) (c : BehaviorContext) : Prop := BoundB g m c.program.scope c

theorem boundBound : Bound subject "bound" bound := ⟨kernel_rfl%, rfl⟩
theorem lateBound : Bound subject "late" late := ⟨kernel_rfl%, rfl⟩
theorem shadowedBound : Bound subject "shadowed" shadowed := ⟨kernel_rfl%, rfl⟩
theorem bothBound : Bound subject "both" both := ⟨kernel_rfl%, rfl⟩
theorem splitBound : Bound subject "split" split := ⟨kernel_rfl%, rfl⟩
theorem nothingModelBound : Bound subject "nothing_model" nothingModel := ⟨kernel_rfl%, rfl⟩
theorem nothingLeftBound : Bound subject "nothing_left" nothingLeft := ⟨kernel_rfl%, rfl⟩
theorem nothingGoalBound : Bound subject "nothing_goal" nothingGoal := ⟨kernel_rfl%, rfl⟩
theorem trappedBound : Bound subject "trapped" trapped := ⟨kernel_rfl%, rfl⟩
theorem pairsBound : Bound subject "pairs" pairs := ⟨kernel_rfl%, rfl⟩
theorem faultyDomainBound : Bound subject "faulty_domain" faultyDomain := ⟨kernel_rfl%, rfl⟩
theorem constrainedBound : Bound subject "constrained" constrained := ⟨kernel_rfl%, rfl⟩
theorem wrongStepBound : Bound subject "wrong_step" wrongStep := ⟨kernel_rfl%, rfl⟩
theorem stateFirstBound : Bound subject "state_first" stateFirst := ⟨kernel_rfl%, rfl⟩
theorem unaskedBound : Bound subject "unasked" unasked := ⟨kernel_rfl%, rfl⟩
theorem viewedBound : Bound views "viewed" viewed := ⟨kernel_rfl%, rfl⟩
theorem viewedFirstBound : Bound views "viewed_first" viewedFirst := ⟨kernel_rfl%, rfl⟩
theorem unviewedBound : Bound views "unviewed" unviewed := ⟨kernel_rfl%, rfl⟩
theorem hiddenBound : Bound views "hidden" hidden := ⟨kernel_rfl%, rfl⟩
theorem shownBound : Bound views "shown" shown := ⟨kernel_rfl%, rfl⟩
theorem constantBound : Bound views "constant" constant := ⟨kernel_rfl%, rfl⟩
theorem forgedBound : Bound views "forged" forged := ⟨kernel_rfl%, rfl⟩
theorem eachBound : Bound views "each" each := ⟨kernel_rfl%, rfl⟩
theorem viewFaultsBound : Bound views "view_faults" viewFaults := ⟨kernel_rfl%, rfl⟩
theorem viewFaultsAfterBound : Bound views "view_faults_after" viewFaultsAfter := ⟨kernel_rfl%, rfl⟩
theorem straysBound : Bound views "strays" strays := ⟨kernel_rfl%, rfl⟩
theorem viewGapsBound : Bound views "view_gaps" viewGaps := ⟨kernel_rfl%, rfl⟩
theorem viewFaultsAsideBound : Bound views "view_faults_aside" viewFaultsAside := ⟨kernel_rfl%, rfl⟩
theorem mappedBound : Bound views "mapped" mapped := ⟨kernel_rfl%, rfl⟩
theorem mappedLateBound : Bound views "mapped_late" mappedLate := ⟨kernel_rfl%, rfl⟩
theorem goalFaultsBound : Bound views "goal_faults" goalFaults := ⟨kernel_rfl%, rfl⟩
theorem goalGapsBound : Bound views "goal_gaps" goalGaps := ⟨kernel_rfl%, rfl⟩
theorem viewNamedBound : Bound views "view_named" viewNamed := ⟨kernel_rfl%, rfl⟩
theorem viewCapturesBound : Bound views "view_captures" viewCaptures := ⟨kernel_rfl%, rfl⟩
theorem viewPairBound : Bound views "view_pair" viewPair := ⟨kernel_rfl%, rfl⟩
theorem viewTwiceBound : Bound views "view_twice" viewTwice := ⟨kernel_rfl%, rfl⟩
theorem viewLabelBound : Bound views "view_label" viewLabel := ⟨kernel_rfl%, rfl⟩
theorem roundBound : Bound rounds "round" round := ⟨kernel_rfl%, rfl⟩

/-! ## The states -/

/-- A state of `cases.spock`. -/
def at' (x : Int) : V := .con 0 [.int x]
def three : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) (.node .leaf (at' 2) .leaf)

/-- One of `views.spock` and of `round.spock`: the number and the bit. -/
def st (n : Int) (b : Bool) : V := .con 0 [.int n, .bool b]
def six : Tree := tree% "views_viewed.cert.json"

theorem six_states : (∀ n ∈ [0, 1, 2], ∀ b ∈ [false, true], six.has (st n b) = true) ∧ six.count = 6 := by
  decide +kernel

/-- 0 and 1 forever. -/
def sway : Loop V := ⟨[], at' 0, [at' 1]⟩
/-- The first state forever, and the bit turned forever. -/
def rest : Loop V := ⟨[], st 0 false, []⟩
def blink : Loop V := ⟨[], st 0 false, [st 0 true]⟩

/-! ## What holds -/

abbrev Held (g : Surface.Graph) (m : String) (c : BehaviorContext) (ps ks : List Occurrence) : Prop :=
  SafeB g m c.program.scope ps ks

/-- The states, and the starts and the steps of every request, by their tree. -/
local macro "base% " bound:term:max all:term:max : term =>
  `(closedB (all := $all) $bound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%))

/-- And then a property by its proof, or a request by its own. -/
local macro "property% " bound:term:max all:term:max older:term:max p:term:max : term =>
  `(propertyB (all := $all) (p := $p) $bound $older kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)
local macro "request% " bound:term:max all:term:max older:term:max p:term:max : term =>
  `(requestB (all := $all) (p := $p) $bound $older (base% $bound $all).2 kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

def boundProof : Proof := proof% "cases_bound.cert.json" "3.0"
def viewedProof : Proof := proof% "views_viewed.cert.json" "3.0"

theorem bound_holds : Held subject "bound" bound [⟨3, 0⟩] [] :=
  property% boundBound three (base% boundBound three).1 boundProof
theorem nothing_model_holds : Held subject "nothing_model" nothingModel [⟨3, 0⟩] [] :=
  property% nothingModelBound three (base% nothingModelBound three).1 (proof% "cases_nothing_model.cert.json" "3.0")
theorem nothing_goal_holds : Held subject "nothing_goal" nothingGoal [⟨3, 0⟩] [] :=
  property% nothingGoalBound three (base% nothingGoalBound three).1 (proof% "cases_nothing_goal.cert.json" "3.0")
theorem split_first_holds : Held subject "split" split [⟨3, 0⟩] [] :=
  property% splitBound three (base% splitBound three).1 (proof% "cases_split.cert.json" "3.0")

/-- **One fairness for both.** The property and the fair request hold together, by the same instances. -/
theorem both_holds : Held subject "both" both [⟨3, 0⟩] [⟨5, 0⟩] :=
  property% bothBound three (request% bothBound three (base% bothBound three).1
      (fairProof% "cases_both.cert.json" "5.0"))
    (proof% "cases_both.cert.json" "3.0")

theorem viewed_holds : Held views "viewed" viewed [⟨3, 0⟩] [] :=
  property% viewedBound six (base% viewedBound six).1 viewedProof
theorem viewed_first_holds : Held views "viewed_first" viewedFirst [⟨3, 0⟩] [] :=
  property% viewedFirstBound six (base% viewedFirstBound six).1 viewedProof
theorem shown_holds : Held views "shown" shown [⟨3, 0⟩] [] :=
  property% shownBound six (base% shownBound six).1 (proof% "views_shown.cert.json" "3.0")
theorem each_holds : Held views "each" each [⟨3, 0⟩] [] :=
  property% eachBound six (base% eachBound six).1 (proof% "views_each.cert.json" "3.0")
theorem strays_holds : Held views "strays" strays [⟨3, 0⟩] [] :=
  property% straysBound six (base% straysBound six).1 (proof% "views_strays.cert.json" "3.0")

/-- The views of a spec, at the image of each state: a number that changes, and one that never does. -/
theorem mapped_holds : Held views "mapped" mapped [⟨3, 0⟩] [⟨5, 1⟩, ⟨5, 0⟩] :=
  property% mappedBound six (request% mappedBound six (request% mappedBound six (base% mappedBound six).1
    (fairProof% "views_mapped.cert.json" "5.0")) (fairProof% "views_mapped.cert.json" "5.1"))
    (proof% "views_mapped.cert.json" "3.0")

/-- The faults and the gaps of a spec's view leave the property of the model as it is. -/
theorem goal_faults_property : Held views "goal_faults" goalFaults [⟨3, 0⟩] [] :=
  property% goalFaultsBound six (base% goalFaultsBound six).1 (proof% "views_goal_faults.cert.json" "3.0")
theorem goal_gaps_property : Held views "goal_gaps" goalGaps [⟨3, 0⟩] [] :=
  property% goalGapsBound six (base% goalGapsBound six).1 (proof% "views_goal_gaps.cert.json" "3.0")

/-! ## What fails -/

abbrev Fails (g : Surface.Graph) (m : String) (c : BehaviorContext) (k : Occurrence) (l : Loop V) : Prop :=
  ViolationB g m c.program.scope k l

/-- With a view the whole tree is looked at. -/
local macro "sees% " all:term:max : term =>
  `(seesB (all := $all) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

theorem late_fails : Fails subject "late" late ⟨3, 0⟩ sway := violationB lateBound (seesB_plain rfl) kernel_rfl%
theorem shadowed_fails : Fails subject "shadowed" shadowed ⟨3, 0⟩ sway :=
  violationB shadowedBound (seesB_plain rfl) kernel_rfl%
theorem split_fails : Fails subject "split" split ⟨3, 1⟩ sway := violationB splitBound (seesB_plain rfl) kernel_rfl%
theorem nothing_left_fails : Fails subject "nothing_left" nothingLeft ⟨3, 0⟩ sway :=
  violationB nothingLeftBound (seesB_plain rfl) kernel_rfl%
theorem unviewed_fails : Fails views "unviewed" unviewed ⟨3, 0⟩ blink :=
  violationB unviewedBound (seesB_plain rfl) kernel_rfl%
theorem hidden_fails : Fails views "hidden" hidden ⟨3, 0⟩ rest := violationB hiddenBound (sees% six) kernel_rfl%
theorem constant_fails : Fails views "constant" constant ⟨3, 0⟩ rest := violationB constantBound (sees% six) kernel_rfl%
theorem mapped_late_fails : Fails views "mapped_late" mappedLate ⟨3, 0⟩ blink :=
  violationB mappedLateBound (seesB_plain rfl) kernel_rfl%

/-- The same lasso breaks the request of `split`, whose spec has no view. -/
theorem split_broken : BrokenB subject "split" split.program.scope ⟨5, 0⟩ 0 sway :=
  brokenB splitBound (seesB_plain rfl) (goalSeesB_plain kernel_rfl%) kernel_rfl%

/-- The image is 0 forever, and the view of the spec is asked to change. -/
theorem mapped_late_broken : BrokenB views "mapped_late" mappedLate.program.scope ⟨5, 0⟩ 0 blink :=
  brokenB mappedLateBound (seesB_plain rfl)
    (goalSeesB (all := six) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%) kernel_rfl%

theorem late_never {scope ps ks} (mem : ⟨3, 0⟩ ∈ ps) : ¬ SafeB subject "late" scope ps ks :=
  fun h => exclusiveB h mem late_fails
theorem bound_never {scope l} : ¬ ViolationB subject "bound" scope ⟨3, 0⟩ l := exclusiveB bound_holds (by simp)
theorem viewed_never {scope l} : ¬ ViolationB views "viewed" scope ⟨3, 0⟩ l := exclusiveB viewed_holds (by simp)

/-- **Forged back edges.** A loop that no step closes, one that skips a state, one that rests where the fairness asks
for a step, and one that starts elsewhere are no behaviors. Nor is the lasso one of the model with every value. -/
theorem late_forged : brokenT late.temporal ⟨3, 0⟩ sway = true ∧
    brokenT late.temporal ⟨3, 0⟩ ⟨[], at' 0, [at' 1, at' 2]⟩ = false ∧
    brokenT late.temporal ⟨3, 0⟩ ⟨[], at' 0, [at' 2]⟩ = false ∧
        brokenT late.temporal ⟨3, 0⟩ ⟨[at' 0], at' 1, []⟩ = false ∧
    brokenT late.temporal ⟨3, 0⟩ ⟨[], at' 0, []⟩ = false ∧ brokenT late.temporal ⟨3, 0⟩ ⟨[], at' 1, [at' 0]⟩ = false ∧
    brokenT late.temporal ⟨3, 1⟩ sway = false ∧ brokenT bound.temporal ⟨3, 0⟩ sway = false := by decide +kernel

/-- A proof belongs to one fairness: not without the value 2, with it shadowed, or without the view. -/
theorem other_proofs : proves bound.temporal ⟨3, 0⟩ three boundProof = true ∧
    proves late.temporal ⟨3, 0⟩ three boundProof = false ∧ proves shadowed.temporal ⟨3, 0⟩ three boundProof = false ∧
    proves nothingLeft.temporal ⟨3, 0⟩ three boundProof = false ∧ proves viewed.temporal ⟨3, 0⟩ six viewedProof = true ∧
    proves unviewed.temporal ⟨3, 0⟩ six viewedProof = false ∧
        proves constant.temporal ⟨3, 0⟩ six viewedProof = false := by
  decide +kernel

/-! ## The binders -/

/-- **The inner binder is the one that is read.** Both values are listed, and the action is `to(0)`. -/
theorem shadowed_instances : shadowed.model.expansion.instances =
      [⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, true, ["z", "z"], [.int 2, .int 0]⟩] ∧
    (shadowed.temporal.fairness.clauses.map fun k => shadowed.temporal.fairness.changes k (at' 1)) =
      [.ok [at' 0, at' 2], .ok [at' 0]] := by decide +kernel

/-- The property and the request see the same list, and so does the claim. -/
theorem both_shared : both.temporal.fairness = both.fair.model.fairness ∧
    both.model.expansion.instances = [⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, true, ["z"], [.int 0]⟩,
      ⟨⟨2, 1⟩, true, ["z"], [.int 2]⟩] := ⟨rfl, kernel_rfl%⟩

/-! ## What a view changes -/

/-- For each clause, is it enabled at `v`, and does the step to each of `ws` take it? -/
def conditions (f : Fairness) (v : V) (ws : List V) : List (Bool × List Bool) :=
  f.clauses.map fun k => (!f.idle k v, ws.map (f.took k v))

/-- **A transition of the hidden field alone.** `flip` is a step of `next` and changes the state. With the view it takes
nothing, and by itself it is not even enabled. -/
theorem hidden_steps : ∀ n ∈ [0, 1, 2], ∀ b ∈ [false, true],
    conditions viewed.temporal.fairness (st n b) [st ((n + 1) % 3) b, st n (!b)] = [(true, [true, false])] ∧
    conditions unviewed.temporal.fairness (st n b) [st ((n + 1) % 3) b, st n (!b)] = [(true, [true, true])] ∧
    conditions hidden.temporal.fairness (st n b) [st ((n + 1) % 3) b, st n (!b)] = [(false, [false, false])] ∧
    conditions shown.temporal.fairness (st n b) [st ((n + 1) % 3) b, st n (!b)] = [(true, [false, true])] := by
  decide +kernel

/-- **A constant view.** No result changes it, so the clause asks for nothing. -/
theorem constant_steps :
    six.every (fun v => constant.temporal.fairness.clauses.all (constant.temporal.fairness.idle · v)) =
    true := kernel_rfl%

/-- **A forged label.** `twist` changes the number just as `tick` does, which is enabled, but its result is no result of
`tick`. So it does not take the clause, and only the exact successor would. -/
theorem forged_steps : ∀ n ∈ [0, 1, 2], ∀ b ∈ [false, true],
    conditions forged.temporal.fairness (st n b) [st ((n + 1) % 3) (!b), st ((n + 1) % 3) b, st n b] =
      [(true, [false, true, false])] := by decide +kernel

theorem forged_open {scope ps ks} (h : SafeB views "forged" scope ps ks) : ps = [] ∧ ks = [] := by
  obtain ⟨c, b, _⟩ := id h
  cases Except.ok.inj (forgedBound.1.symm.trans b.1)
  exact unclosedB (xs := paths% "views_forged.cert.json") (v := stuckState% "views_forged.cert.json")
    (p := stuckProof% "views_forged.cert.json") b kernel_rfl% (mem_iff.mp kernel_rfl%) kernel_rfl% h

/-! ### The model of `spock_engine/tests/probe.rs` -/

/-- The state without its bit, as the map of `round` gives it. -/
def settled (n : Int) : V := st n false

/-- **What the engine's probe finds at each state**, as `a_probe_evaluates_each_state_of_the_walk` asserts it, for the
tick and then the flip. Of the spec: `next` is enabled, and the tick takes it but not the flip, whose images are equal.
`to(k)` is enabled for the next hour alone, and the tick takes it. Of the model: only the flip takes the flip. -/
theorem round_probe : ∀ n ∈ [0, 1, 2], ∀ b ∈ [false, true],
    (round.goals.map fun f => ([st n b, st ((n + 1) % 3) b, st n (!b)].map f.refined.imageOf,
      conditions f.goals.fairness (settled n) [settled ((n + 1) % 3), settled n])) =
        [([.ok (settled n), .ok (settled ((n + 1) % 3)), .ok (settled n)],
          (true, [true, false]) :: [0, 1, 2].map fun k => ((n + 1) % 3 == k, [(n + 1) % 3 == k, false]))] ∧
    conditions round.temporal.fairness (st n b) [st ((n + 1) % 3) b, st n (!b)] = [(true, [false, true])] := by
  decide +kernel

/-- **And the rows that it lists**, as `a_probe_lists_the_instances_of_each_side` does: the first condition, one for
each hour of the second, and the model's own. The view is the number. -/
theorem round_instances : (round.goals.map fun f => (f.goals.instances, f.views)) =
      [([⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, true, ["k"], [.int 0]⟩, ⟨⟨2, 1⟩, true, ["k"], [.int 1]⟩,
        ⟨⟨2, 1⟩, true, ["k"], [.int 2]⟩], [⟨2, 0⟩])] ∧
    round.model.expansion.instances = [⟨⟨3, 0⟩, false, [], []⟩] ∧ round.model.views = [] ∧
    (round.goals.map fun f => [0, 1, 2].map fun n =>
      seenBy f.goals.table (f.goals.table.funcs.length - 1) (settled n))
          = [[.ok (.int 0), .ok (.int 1), .ok (.int 2)]] := by
  decide +kernel

/-- The flip forever is fair for the model, and never moves the number. -/
theorem round_broken : BrokenB rounds "round" round.program.scope ⟨4, 0⟩ 0 blink :=
  brokenB roundBound (seesB_plain rfl)
    (goalSeesB (all := six) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%) kernel_rfl%

/-! ## A view without a meaning is no verdict -/

/-- What the clauses give at a state: values, a fault or a gap. -/
def kinds (f : Fairness) (v : V) : List String := f.clauses.map fun k => match f.changes k v with
  | .ok _ => "ok"
  | .fault => "fault"
  | .gap _ => "gap"

/-- **A fault and a gap are told apart, and neither is a view that does not change.** The view of `view_faults_after`
has a value at every state of the model, and none at the result 9, which no step goes to. -/
theorem view_kinds : ([0, 1, 2].map fun n => kinds viewFaults.temporal.fairness (st n false))
    = [["fault"], ["fault"], ["ok"]] ∧
    ([0, 1, 2].map fun n => kinds viewGaps.temporal.fairness (st n false)) = [["gap"], ["gap"], ["gap"]] ∧
    ([0, 1, 2].map fun n => kinds viewFaultsAfter.temporal.fairness (st n false)) = [["ok"], ["ok"], ["fault"]] ∧
    ([0, 1, 2].map fun n => kinds strays.temporal.fairness (st n false)) = [["ok"], ["ok"], ["ok"]] ∧
    ([0, 1, 2].map fun n => kinds viewFaultsAside.temporal.fairness (st n false)) = [["ok"], ["fault"], ["ok"]] := by
  decide +kernel

/-- Nothing holds and nothing fails, under any scope. -/
abbrev Silent (g : Surface.Graph) (m : String) : Prop :=
  (∀ scope ps ks, SafeB g m scope ps ks → ps = [] ∧ ks = []) ∧ (∀ scope k l, ¬ ViolationB g m scope k l) ∧
    ∀ scope k i l, ¬ BrokenB g m scope k i l

theorem view_faults_silent : Silent views "view_faults" :=
  blindB (xs := paths% "views_view_faults.cert.json") (v := st 1 false) viewFaultsBound.1 kernel_rfl%
theorem view_gaps_silent : Silent views "view_gaps" :=
  blindB (xs := paths% "views_view_gaps.cert.json") (v := st 1 false) viewGapsBound.1 kernel_rfl%
theorem view_faults_after_silent : Silent views "view_faults_after" :=
  blindB (xs := paths% "views_view_faults_after.cert.json") (v := st 2 false) viewFaultsAfterBound.1 kernel_rfl%

/-- **Nor is a lasso that keeps away from the fault.** By its own states it is a fair behavior that breaks the
property. -/
theorem view_faults_aside_silent : brokenT viewFaultsAside.temporal ⟨3, 0⟩ rest = true ∧
    Silent views "view_faults_aside" :=
  ⟨kernel_rfl%, blindB (xs := paths% "views_view_faults_aside.cert.json") (v := st 1 false) viewFaultsAsideBound.1
    kernel_rfl%⟩

/-- The same for the view of a spec, at an image. -/
theorem goal_faults_silent : (∀ scope ps ks, ⟨5, 0⟩ ∈ ks → ¬ SafeB views "goal_faults" scope ps ks) ∧
    ∀ scope i l, ¬ BrokenB views "goal_faults" scope ⟨5, 0⟩ i l :=
  blindB_goal (xs := paths% "views_goal_faults.cert.json") (v := st 1 false) goalFaultsBound.1 kernel_rfl%
theorem goal_gaps_silent : (∀ scope ps ks, ⟨5, 0⟩ ∈ ks → ¬ SafeB views "goal_gaps" scope ps ks) ∧
    ∀ scope i l, ¬ BrokenB views "goal_gaps" scope ⟨5, 0⟩ i l :=
  blindB_goal (xs := paths% "views_goal_gaps.cert.json") (v := st 1 false) goalGapsBound.1 kernel_rfl%

/-- No certificate passes there either. -/
theorem view_proofs : proves viewFaults.temporal ⟨3, 0⟩ six viewedProof = false ∧
    proves viewGaps.temporal ⟨3, 0⟩ six viewedProof = false ∧
    proves viewFaultsAfter.temporal ⟨3, 0⟩ six (proof% "views_strays.cert.json" "3.0") = false ∧
    viewFaultsAside.sees six = false ∧ viewed.sees six = true ∧
        goalFaults.goalSees ⟨5, 0⟩ six = false := by decide +kernel

/-! ## What is not judged -/

/-- What becomes of each property, and then of each request. -/
def fate (c : BehaviorContext) : List (Occurrence × String) :=
  (c.asks.map fun (k, a) => (k, match a with
    | .selected _ => "selected" | .constrained => "constrained" | .reduced => "reduced"
    | .unfair _ => "unfair" | .unsupported _ => "unsupported")) ++
  c.owes.map fun (k, a) => (k, match a with
    | .plain _ => "plain" | .selected _ => "selected" | .vacant _ => "vacant" | .constrained => "constrained"
    | .reduced => "reduced" | .unfair _ => "unfair" | .unsupported _ => "unsupported")

theorem fates : [pairs, faultyDomain, viewNamed, viewCaptures, viewPair, viewTwice, viewLabel].map fate =
      List.replicate 7 [(⟨3, 0⟩, "unfair")] ∧
    fate constrained = [(⟨3, 0⟩, "constrained")] ∧ fate unasked = [] ∧
    fate nothingGoal = [(⟨3, 0⟩, "selected"), (⟨5, 0⟩, "vacant")] ∧
    fate bound = [(⟨3, 0⟩, "selected")] := by decide +kernel

/-- No claim, under any description, says that the property holds or fails. -/
def Uncredited (m : String) : Prop :=
  (∀ scope ks ps rs r pending hs is, ⟨3, 0⟩ ∈ hs → ¬ Claim subject m scope ks ps rs r pending (.holds hs is)) ∧
    ∀ scope ks ps rs r pending l, ¬ Claim subject m scope ks ps rs r pending (.refuted ⟨3, 0⟩ l)

/-- **What is `unfair` earns no credit.** -/
theorem unfair_credit {m c} (read : readB subject m = .ok c) (no : ⟨3, 0⟩ ∉ c.selected) : Uncredited m := by
  obtain ⟨holds, fails⟩ := (unjudgedB read).1 no
  exact ⟨fun _ _ _ _ _ _ _ _ mem ⟨_, _, _, v⟩ => holds _ _ _ mem v, fun _ _ _ _ _ _ _ ⟨_, _, _, v⟩ => fails _ _ v⟩

theorem pairs_credit : Uncredited "pairs" := unfair_credit pairsBound.1 (by decide +kernel)
theorem faulty_domain_credit : Uncredited "faulty_domain" := unfair_credit faultyDomainBound.1 (by decide +kernel)
theorem constrained_credit : Uncredited "constrained" := unfair_credit constrainedBound.1 (by decide +kernel)

theorem captures_silent : (∀ scope ps ks, ⟨3, 0⟩ ∈ ps → ¬ SafeB views "view_captures" scope ps ks) ∧
    ∀ scope l, ¬ ViolationB views "view_captures" scope ⟨3, 0⟩ l :=
  (unjudgedB viewCapturesBound.1).1 (by decide +kernel)

/-- A clause of the spec without an instance leaves the request open, although the property holds. -/
theorem nothing_goal_silent : (∀ scope ps ks, ⟨5, 0⟩ ∈ ks → ¬ SafeB subject "nothing_goal" scope ps ks) ∧
    ∀ scope i l, ¬ BrokenB subject "nothing_goal" scope ⟨5, 0⟩ i l :=
  (unjudgedB nothingGoalBound.1).2 (by decide +kernel)

/-- `to(9)` is enabled at 1 forever, and never taken. So the invariant does not hold here, although no state breaks
it. -/
theorem trapped_open {scope ps ks} (h : SafeB subject "trapped" scope ps ks) : ps = [] ∧ ks = [] := by
  obtain ⟨c, b, _⟩ := id h
  cases Except.ok.inj (trappedBound.1.symm.trans b.1)
  exact unclosedB (xs := [(at' 1, some (at' 0)), (at' 0, none)]) (v := at' 1)
      (p := stuckProof% "cases_trapped.cert.json") b
    kernel_rfl% (by simp) kernel_rfl% h

/-- A step that is none of the spec, and a state that fails, come first. -/
theorem wrong_step_fails : UnsafeB subject "wrong_step" wrongStep.program.scope [at' 0, at' 1, at' 0] (.step ⟨5, 0⟩) :=
  unsafeB wrongStepBound kernel_rfl%

theorem wrong_step_never {scope ps ks} (mem : ⟨5, 0⟩ ∈ ks) : ¬ SafeB subject "wrong_step" scope ps ks :=
  fun h => (exclusiveB_steps h wrong_step_fails).1 mem

theorem state_first_both : Fails subject "state_first" stateFirst ⟨3, 0⟩ sway ∧
    ∀ scope ps ks, ¬ SafeB subject "state_first" scope ps ks := by
  refine ⟨violationB stateFirstBound (seesB_plain rfl) kernel_rfl%, fun scope ps ks h => ?_⟩
  exact exclusiveC (safeC_of_safeS (safeS_of_safeR (safeR_of_safeB h)))
    (violationC (tr := [at' 2, at' 1, at' 0]) (f := .predicateFalse 0)
      (boundC_of_boundS (boundS_of_boundR (boundR_of_boundB stateFirstBound))) kernel_rfl%)

/-! ## Claims -/

def lists (c : BehaviorContext) : Lists :=
  ⟨c.asks, c.owes, c.model.expansion.instances, c.model.expansion.vacant, c.model.views⟩

theorem bound_claim : Claim subject "bound" .Full [] none [] (lists bound) [] (.holds [⟨3, 0⟩] []) :=
  (kernel_rfl% : pendingOf subject "bound" (.holds [⟨3, 0⟩] []) = []) ▸
    claim (coverage := bound.program.scope) kernel_rfl% bound_holds

theorem both_claim : Claim subject "both" .Full [] none [(⟨5, 0⟩, .fair)] (lists both) [] (.holds [⟨3, 0⟩] [⟨5, 0⟩]) :=
  (kernel_rfl% : pendingOf subject "both" (.holds [⟨3, 0⟩] [⟨5, 0⟩]) = []) ▸
    claim (coverage := both.program.scope) kernel_rfl% both_holds

theorem viewed_claim : Claim views "viewed" .Full [] none [] (lists viewed) [] (.holds [⟨3, 0⟩] []) :=
  (kernel_rfl% : pendingOf views "viewed" (.holds [⟨3, 0⟩] []) = []) ▸
    claim (coverage := viewed.program.scope) kernel_rfl% viewed_holds

theorem round_claim : Claim rounds "round" .Full [] none [(⟨4, 0⟩, .fair)] (lists round) [] (.broken ⟨4, 0⟩ 0 blink) :=
  (kernel_rfl% : pendingOf rounds "round" (.broken ⟨4, 0⟩ 0 blink) = []) ▸
    claim (coverage := round.program.scope) kernel_rfl% round_broken

theorem claims_apart {scope ks ps rs r pending hs is} (mem : ⟨3, 0⟩ ∈ hs) :
    ¬ Claim subject "late" scope ks ps rs r pending (.holds hs is) :=
  fun ⟨_, _, _, v⟩ => late_never mem v

/-- **One thing decided leaves the rest open, and the fairness with it.** -/
theorem both_scopes :
    let says := fun s o => describes subject "both" s [] none [(⟨5, 0⟩, .fair)] (lists both) both.program.scope o
    says (.Projected ("fairness", 2) [("refines", 5)]) (.holds [⟨3, 0⟩] []) = true ∧
    says (.Projected ("fairness", 2) [("properties", 3)]) (.holds [] [⟨5, 0⟩]) = true ∧
    says (.Projected ("fairness", 2) [("properties", 3), ("refines", 5)]) (.holds [] []) = true ∧
    says .Full (.holds [⟨3, 0⟩] []) = false ∧ says .Full (.holds [] [⟨5, 0⟩]) = false ∧
    says .Full (.older (.older (.states .safe))) = false := by decide +kernel

theorem split_open : (pendingOf subject "split" (.refuted ⟨3, 1⟩ sway)).map (·.at_) = [⟨5, 0⟩] ∧
    unproved (.refuted ⟨3, 1⟩ sway) split.asks = [⟨3, 0⟩] ∧
    unproved (.broken ⟨5, 0⟩ 0 sway) split.asks = [⟨3, 0⟩, ⟨3, 1⟩] := by decide +kernel

/-- **A clause without an instance keeps the fairness open**, whether the property holds or fails, and no claim can
hide it. One of the spec keeps the request open. -/
theorem nothing_scopes :
    let says := fun m c s l o => describes subject m s [] none (c.refined.standings) l
        (BehaviorContext.program c).scope o
    says "nothing_model" nothingModel (.Projected ("fairness", 2) []) (lists nothingModel) (.holds [⟨3, 0⟩] []) = true ∧
    says "nothing_model" nothingModel .Full (lists nothingModel) (.holds [⟨3, 0⟩] []) = false ∧
    says "nothing_model" nothingModel .Full { lists nothingModel with vacant := [] } (.holds [⟨3, 0⟩] []) = false ∧
    says "nothing_left" nothingLeft (.Projected ("fairness", 2) []) (lists nothingLeft) (.refuted ⟨3, 0⟩ sway) = true ∧
    says "nothing_left" nothingLeft .Full (lists nothingLeft) (.refuted ⟨3, 0⟩ sway) = false ∧
    says "nothing_goal" nothingGoal (.Projected ("fairness", 2) [("refines", 5)]) (lists nothingGoal)
      (.holds [⟨3, 0⟩] []) = true := by decide +kernel

/-- Nor can it hide a value, a view or a standing. -/
theorem lists_fixed :
    describes subject "late" .Full [] none [] (lists bound) late.program.scope (.refuted ⟨3, 0⟩ sway) = false ∧
    describes subject "bound" .Full [] none [] (lists late) bound.program.scope (.holds [⟨3, 0⟩] []) = false ∧
    describes views "viewed" .Full [] none [] { lists viewed with views := [] } viewed.program.scope
      (.holds [⟨3, 0⟩] []) = false ∧
    describes subject "pairs" .Full [] none [] (lists bound) pairs.program.scope (.holds [⟨3, 0⟩] []) = false := by
  decide +kernel

/-! ## The older readers -/

/-- What was open stays open there: a binder for the properties, a view for the requests. -/
def boundT : TemporalContext := temporal% "cases.json" "bound"
def mappedF : FairContext := fair% "views.json" "mapped"

theorem older_open : BoundT subject "bound" bound.program.scope boundT ∧ boundT.judged.length = 0 ∧
    BoundF views "mapped" mapped.program.scope mappedF ∧ mappedF.judged.length = 0 :=
  ⟨⟨kernel_rfl%, rfl⟩, kernel_rfl%, ⟨kernel_rfl%, rfl⟩, kernel_rfl%⟩

end F0.V11.BehaviorControls

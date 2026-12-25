import V11FairRefineQuote
import CanonicalQuote
import FairRefineStatementV11

/-!
# Ways a verdict about a fair refinement could be wrong, misplaced or empty

Each is refuted for a model of `controls/fair_refine/cases.spock` or `procs.spock`, as `readF` reads it.
`controls/fair_refine/run.py` compiles this beside the exported graphs and what `V11FairRefineSearch` proposes, and
compares each model with the Rust engine. The lassos of `cases.spock` are written by hand.
-/

namespace F0.V11.FairRefineControls
open FairRefineStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "cases.json"
def procs : Surface.Graph := inputGraph% "procs.json"

def at' (x : Int) : V := .con 0 [.int x]

/-- A behavior through states by their numbers: the stem, and then the loop. -/
def lasso (stem : List Int) (head : Int) (tail : List Int) : Loop V := ⟨stem.map at', at' head, tail.map at'⟩

def three : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) (.node .leaf (at' 2) .leaf)

def arrives : FairContext := fair% "cases.json" "arrives"
def named : FairContext := fair% "cases.json" "named"
def cycle : FairContext := fair% "cases.json" "cycle"
def idle : FairContext := fair% "cases.json" "idle"
def several : FairContext := fair% "cases.json" "several"
def strongGoal : FairContext := fair% "cases.json" "strong_goal"
def closing : FairContext := fair% "cases.json" "closing"
def each : FairContext := fair% "cases.json" "each"
def pairs : FairContext := fair% "cases.json" "pairs"
def bounded : FairContext := fair% "cases.json" "bound"
def nothingGoal : FairContext := fair% "cases.json" "nothing_goal"
def nothingModel : FairContext := fair% "cases.json" "nothing_model"
def faultyGoal : FairContext := fair% "cases.json" "faulty_goal"
def faultyDomain : FairContext := fair% "cases.json" "faulty_domain"
def faultyMap : FairContext := fair% "cases.json" "faulty_map"
def endless : FairContext := fair% "cases.json" "endless"
def viewed : FairContext := fair% "cases.json" "viewed"
def viewedModel : FairContext := fair% "cases.json" "viewed_model"
def trapped : FairContext := fair% "cases.json" "trapped"
def constrained : FairContext := fair% "cases.json" "constrained"
def wrongStep : FairContext := fair% "cases.json" "wrong_step"
def wrongStart : FairContext := fair% "cases.json" "wrong_start"
def stateFirst : FairContext := fair% "cases.json" "state_first"
def asked : FairContext := fair% "cases.json" "asked"
def every : FairContext := fair% "procs.json" "every"
def one : FairContext := fair% "procs.json" "one"
def reduced : FairContext := fair% "procs.json" "reduced"

/-- The context is what the source reads as, under the scope of its states. -/
abbrev Bound (m : String) (c : FairContext) : Prop := BoundF subject m c.program.scope c

theorem arrivesBound : Bound "arrives" arrives := ⟨kernel_rfl%, rfl⟩
theorem namedBound : Bound "named" named := ⟨kernel_rfl%, rfl⟩
theorem cycleBound : Bound "cycle" cycle := ⟨kernel_rfl%, rfl⟩
theorem idleBound : Bound "idle" idle := ⟨kernel_rfl%, rfl⟩
theorem severalBound : Bound "several" several := ⟨kernel_rfl%, rfl⟩
theorem strongGoalBound : Bound "strong_goal" strongGoal := ⟨kernel_rfl%, rfl⟩
theorem closingBound : Bound "closing" closing := ⟨kernel_rfl%, rfl⟩
theorem eachBound : Bound "each" each := ⟨kernel_rfl%, rfl⟩
theorem pairsBound : Bound "pairs" pairs := ⟨kernel_rfl%, rfl⟩
theorem boundedBound : Bound "bound" bounded := ⟨kernel_rfl%, rfl⟩
theorem nothingGoalBound : Bound "nothing_goal" nothingGoal := ⟨kernel_rfl%, rfl⟩
theorem nothingModelBound : Bound "nothing_model" nothingModel := ⟨kernel_rfl%, rfl⟩
theorem faultyGoalBound : Bound "faulty_goal" faultyGoal := ⟨kernel_rfl%, rfl⟩
theorem faultyDomainBound : Bound "faulty_domain" faultyDomain := ⟨kernel_rfl%, rfl⟩
theorem faultyMapBound : Bound "faulty_map" faultyMap := ⟨kernel_rfl%, rfl⟩
theorem endlessBound : Bound "endless" endless := ⟨kernel_rfl%, rfl⟩
theorem viewedBound : Bound "viewed" viewed := ⟨kernel_rfl%, rfl⟩
theorem viewedModelBound : Bound "viewed_model" viewedModel := ⟨kernel_rfl%, rfl⟩
theorem trappedBound : Bound "trapped" trapped := ⟨kernel_rfl%, rfl⟩
theorem constrainedBound : Bound "constrained" constrained := ⟨kernel_rfl%, rfl⟩
theorem wrongStepBound : Bound "wrong_step" wrongStep := ⟨kernel_rfl%, rfl⟩
theorem wrongStartBound : Bound "wrong_start" wrongStart := ⟨kernel_rfl%, rfl⟩
theorem stateFirstBound : Bound "state_first" stateFirst := ⟨kernel_rfl%, rfl⟩
theorem askedBound : Bound "asked" asked := ⟨kernel_rfl%, rfl⟩
theorem everyBound : BoundF procs "every" every.program.scope every := ⟨kernel_rfl%, rfl⟩
theorem oneBound : BoundF procs "one" one.program.scope one := ⟨kernel_rfl%, rfl⟩
theorem reducedBound : BoundF procs "reduced" reduced.program.scope reduced := ⟨kernel_rfl%, rfl⟩

/-! ## Requests that hold -/

abbrev Held (m : String) (c : FairContext) (ks : List Occurrence) : Prop := SafeF subject m c.program.scope ks

/-- The states, the starts and the steps by their tree, and then the request by its proof. -/
local macro "held% " bound:term:max all:term:max p:term:max : term =>
  `(closedF (all := $all) (p := $p) $bound ⟨rfl, rfl⟩
  kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
  (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%)

def arrivesProof : FairProof := fairProof% "cases_arrives.cert.json" "3.0"

theorem arrives_holds : Held "arrives" arrives [⟨3, 0⟩] := held% arrivesBound three arrivesProof
theorem named_holds : Held "named" named [⟨3, 0⟩] := held% namedBound three (fairProof% "cases_named.cert.json" "3.0")
theorem closing_holds : Held "closing" closing [⟨3, 0⟩] :=
  held% closingBound three (fairProof% "cases_closing.cert.json" "3.0")
theorem pairs_holds : Held "pairs" pairs [⟨3, 0⟩] := held% pairsBound three (fairProof% "cases_pairs.cert.json" "3.0")
theorem bound_holds : Held "bound" bounded [⟨3, 0⟩] :=
  held% boundedBound three (fairProof% "cases_bound.cert.json" "3.0")
theorem nothing_model_holds : Held "nothing_model" nothingModel [⟨3, 0⟩] :=
  held% nothingModelBound three (fairProof% "cases_nothing_model.cert.json" "3.0")
theorem asked_holds : Held "asked" asked [⟨3, 0⟩] := held% askedBound three (fairProof% "cases_asked.cert.json" "3.0")
/-- The last of three requests, beside the first, which fails. -/
theorem several_holds : Held "several" several [⟨3, 2⟩] :=
  held% severalBound three (fairProof% "cases_several.cert.json" "3.2")

/-- With a weak fairness for each process, each finishes. That is what both specs ask. -/
def everyStates : Tree := tree% "procs_every.cert.json"

theorem every_holds : SafeF procs "every" every.program.scope [⟨5, 1⟩, ⟨5, 0⟩] :=
  moreF (all := everyStates) (p := fairProof% "procs_every.cert.json" "5.1") everyBound
    (held% everyBound everyStates (fairProof% "procs_every.cert.json" "5.0"))
    kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%

/-- Seen through the map, a fair behavior is one of the spec, with its fairness. -/
theorem arrives_behaves : ∃ f ∈ arrives.judged, ∀ σ, arrives.program.Behaves σ → arrives.model.fairness.Fair σ →
    ∃ τ, f.refined.Follows σ τ ∧ f.refined.Behaves τ ∧ f.goals.fairness.Fair τ := by
  obtain ⟨c, bound, _, holds⟩ := arrives_holds
  cases Except.ok.inj (arrivesBound.1.symm.trans bound.1)
  obtain ⟨f, hf, _, h⟩ := holds ⟨3, 0⟩ (by simp)
  exact ⟨f, hf, fun σ => h.behaves rfl⟩

/-! ## Requests that a fair behavior breaks -/

/-- 0 and 1 forever. -/
def sway : Loop V := lasso [] 0 [1]
/-- 0, 1, and then 2 forever. -/
def ends : Loop V := lasso [0, 1] 2 []

abbrev Fails (m : String) (c : FairContext) (k : Occurrence) (i : Nat) (l : Loop V) : Prop :=
  ViolationF subject m c.program.scope k i l

/-- **Two states of the model, and one of the spec.** The model takes a step again and again, and the spec none,
although `up` is enabled all the time. -/
theorem cycle_fails : Fails "cycle" cycle ⟨3, 0⟩ 0 sway := violationF cycleBound kernel_rfl%
theorem idle_fails : Fails "idle" idle ⟨2, 0⟩ 0 (lasso [] 0 []) := violationF idleBound kernel_rfl%
theorem several_fails : Fails "several" several ⟨3, 0⟩ 0 sway := violationF severalBound kernel_rfl%
theorem strong_goal_fails : Fails "strong_goal" strongGoal ⟨3, 0⟩ 0 sway := violationF strongGoalBound kernel_rfl%
theorem each_fails : Fails "each" each ⟨3, 0⟩ 1 sway := violationF eachBound kernel_rfl%

/-- The state of the spec is the same at both places, its action is enabled, and no step takes it. The fairness of
the model holds, and that of the spec is no part of it. -/
theorem cycle_images : (cycle.judged.map fun f => (sway.states.map f.refined.imageOf,
      f.goals.fairness.clauses.map fun k =>
        (f.goals.fairness.idle k (at' 0), f.goals.fairness.took k (at' 0) (at' 0)))) =
        [([.ok (at' 0), .ok (at' 0)], [(false, false)])] ∧
    (cycle.model.fairness.clauses.map (cycle.model.fairness.kept sway)) = [true] ∧
    (arrives.model.fairness.clauses.map (arrives.model.fairness.kept sway)) = [true, false] := by decide +kernel

theorem cycle_never {scope ks} (mem : ⟨3, 0⟩ ∈ ks) : ¬ SafeF subject "cycle" scope ks :=
  fun h => exclusiveF h mem cycle_fails

theorem arrives_never {scope i l} : ¬ ViolationF subject "arrives" scope ⟨3, 0⟩ i l :=
  exclusiveF arrives_holds (by simp)

/-- **One process without its clause.** It never finishes, and the spec asks for each by name (the instance of the
second process), and for a second step. -/
theorem one_fails : ViolationF procs "one" one.program.scope ⟨5, 0⟩ 1 (fairLasso% "procs_one.cert.json" "5.0") ∧
    ViolationF procs "one" one.program.scope ⟨5, 1⟩ 0 (fairLasso% "procs_one.cert.json" "5.1") :=
  ⟨violationF oneBound kernel_rfl%, violationF oneBound kernel_rfl%⟩

/-- The model with both clauses does not have that behavior, and a proof for it is none here. -/
theorem one_apart : brokenF every ⟨5, 0⟩ 1 (fairLasso% "procs_one.cert.json" "5.0") = false ∧
    provesF one ⟨5, 0⟩ everyStates (fairProof% "procs_every.cert.json" "5.0") = false := by decide +kernel

/-! ## Forged lassos -/

/-- What is not the behavior: a stutter that the model's fairness forbids, a loop that a step closes which is none
of the model, one that skips a state, one that starts elsewhere, and one that takes `up`. -/
theorem cycle_forged : brokenF cycle ⟨3, 0⟩ 0 (lasso [] 0 []) = false ∧
    brokenF cycle ⟨3, 0⟩ 0 (lasso [0] 1 []) = false ∧ brokenF cycle ⟨3, 0⟩ 0 (lasso [] 0 [1, 2]) = false ∧
    brokenF cycle ⟨3, 0⟩ 0 (lasso [] 0 [2]) = false ∧ brokenF cycle ⟨3, 0⟩ 0 (lasso [] 1 [0]) = false ∧
    brokenF cycle ⟨3, 0⟩ 0 ends = false ∧ brokenF arrives ⟨3, 0⟩ 0 sway = false := by decide +kernel

/-- **Another place is another request.** Neither the setting, nor the entry, nor the instance can be another. -/
theorem cycle_elsewhere : brokenF cycle ⟨3, 1⟩ 0 sway = false ∧ brokenF cycle ⟨2, 0⟩ 0 sway = false ∧
    brokenF cycle ⟨3, 0⟩ 1 sway = false ∧ brokenF several ⟨3, 0⟩ 0 sway = true ∧
    brokenF several ⟨3, 1⟩ 0 sway = false ∧ brokenF several ⟨3, 2⟩ 0 sway = false := by decide +kernel

/-- **The closing step counts.** `down` is taken by the step from 1 to 0 and by no other of the loop. So the loop
keeps the clause, and one that leaves that step out does not. -/
theorem closing_counts : (closing.judged.map fun f => f.goals.fairness.clauses.map fun k =>
      (f.goals.fairness.took k (at' 0) (at' 1), f.goals.fairness.took k (at' 1) (at' 0),
        f.goals.fairness.broken sway k, f.goals.fairness.broken (lasso [] 1 []) k)) = [[(false, true, false, true)]] ∧
    brokenF closing ⟨3, 0⟩ 0 sway = false := by decide +kernel

/-! ## The values of the binders -/

def z (n : Int) : Instance := ⟨⟨2, 0⟩, true, ["z"], [.int n]⟩

/-- Each value has its own instance, and the loop breaks only the one that it never takes. -/
theorem each_instances : each.standings = [(⟨3, 0⟩, .selected [z 1, z 2])] ∧
    brokenF each ⟨3, 0⟩ 0 sway = false ∧ brokenF each ⟨3, 0⟩ 1 sway = true ∧
    brokenF each ⟨3, 0⟩ 2 sway = false := by decide +kernel

/-- **No value can be left out.** Without `z = 2` nothing would fail. No claim lists the request like that. -/
theorem each_omitted :
    let listed := fun is => describes subject "each" (.Projected ("fairness", 2) [("refines", 3)]) [] none
      [(⟨3, 0⟩, .fair)] ⟨[(⟨3, 0⟩, .selected is)], each.model.instances, []⟩ [] each.program.scope (.older (.states .safe))
    listed [z 1, z 2] = true ∧ listed [z 1] = false ∧ listed [z 2, z 1] = false := by decide +kernel

/-- The second domain reads the value of the first binder, and the values are in the order of the binders. The
clause before them has its own place. -/
theorem pairs_instances : pairs.standings = [(⟨3, 0⟩, .selected [⟨⟨2, 0⟩, false, [], []⟩,
    ⟨⟨2, 1⟩, false, ["a", "b"], [.int 1, .int 0]⟩, ⟨⟨2, 1⟩, false, ["a", "b"], [.int 2, .int 0]⟩,
    ⟨⟨2, 1⟩, false, ["a", "b"], [.int 2, .int 1]⟩])] := kernel_rfl%

/-- Each runs `hop` with its own values: from 0 to 1, from 0 to 2, and from 1 to 2. -/
theorem pairs_run : (pairs.judged.map fun f => (f.goals.fairness.clauses.drop 1).map fun k =>
    (f.goals.fairness.changes k (at' 0), f.goals.fairness.changes k (at' 1))) =
      [[(.ok [at' 1], .ok []), (.ok [at' 2], .ok []), (.ok [], .ok [at' 2])]] := by decide +kernel

/-- So do those of the model: `to(2)` is `finish`, and rules the loop out. -/
theorem bound_instances : bounded.model.instances = [⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, true, ["z"], [.int 0]⟩,
      ⟨⟨2, 1⟩, true, ["z"], [.int 2]⟩] ∧
    bounded.model.fairness.clauses.map (bounded.model.fairness.kept sway) = [true, true, false] := by decide +kernel

/-! ## A domain without values -/

/-- **An empty domain covers nothing.** The spec's clause has no instance, so the request is not judged, although
its other clause holds. -/
theorem nothing_goal_open : nothingGoal.standings = [(⟨3, 0⟩, .vacant [⟨2, 1⟩])] ∧ nothingGoal.judged.length = 0 ∧
    provesF nothingGoal ⟨3, 0⟩ three arrivesProof = false := by decide +kernel

theorem nothing_goal_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeF subject "nothing_goal" scope ks) ∧
    ∀ scope i l, ¬ ViolationF subject "nothing_goal" scope ⟨3, 0⟩ i l :=
  unjudgedF nothingGoalBound.1 (by decide +kernel)

/-- One of the model asks for nothing, and the claim says which. The request holds by the others. -/
theorem nothing_model_open : nothingModel.model.vacant = [⟨2, 2⟩] ∧ nothingModel.model.instances.length = 2 := by
  decide +kernel

/-! ## Forged proofs -/

/-- The certificate with every station of the state changed. -/
def forge (v : V) (f : Station → Station) : Map Station → Map Station
  | .leaf => .leaf
  | .node l w s r => .node (forge v f l) w (if w.same v then f s else s) (forge v f r)

def forged (x : Int) (f : Station → Station) : FairProof :=
  { arrivesProof with stations := forge (at' x) f arrivesProof.stations }

/-- **A forged map**, a step or a result that is left out, a number of another node, and a set without a state. -/
theorem forged_stations : provesF arrives ⟨3, 0⟩ three (forged 0 id) = true ∧
    provesF arrives ⟨3, 0⟩ three (forged 0 ({ · with image := at' 1 })) = false ∧
    provesF arrives ⟨3, 0⟩ three (forged 2 ({ · with image := at' 0 })) = false ∧
    provesF arrives ⟨3, 0⟩ three (forged 1 fun s => { s with next := s.next.drop 1 }) = false ∧
    provesF arrives ⟨3, 0⟩ three (forged 1 ({ · with taken := [[], []] })) = false ∧
    provesF arrives ⟨3, 0⟩ three (forged 1 ({ · with taken := [] })) = false ∧
    provesF arrives ⟨3, 0⟩ three (forged 1 ({ · with nums := [7] })) = false ∧
    provesF arrives ⟨3, 0⟩ three { arrivesProof with stations := .leaf } = false := by decide +kernel

/-- Results of the spec's action that are not its own, a graph without its steps, one that is only claimed to be
empty, and states without a way to a fair behavior. -/
theorem forged_proofs :
    provesF arrives ⟨3, 0⟩ three
      { arrivesProof with images := .node .leaf (at' 0) [[]] (.node .leaf (at' 1) [[]] .leaf) } = false ∧
    provesF arrives ⟨3, 0⟩ three { arrivesProof with images := .leaf } = false ∧
    provesF arrives ⟨3, 0⟩ three { arrivesProof with graphs := [] } = false ∧
    provesF arrives ⟨3, 0⟩ three { arrivesProof with graphs := [([], .done)] } = false ∧
    provesF arrives ⟨3, 0⟩ three
      { arrivesProof with graphs := arrivesProof.graphs.map fun x => (x.1.drop 1, x.2) } = false ∧
    provesF arrives ⟨3, 0⟩ three
      { arrivesProof with graphs := arrivesProof.graphs.map fun x => (x.1, .done) } = false ∧
    provesF arrives ⟨3, 0⟩ three { arrivesProof with ways := .leaf } = false := by decide +kernel

/-- Nor is it a proof of another request, on fewer states, or for the model without the strong clause. -/
theorem other_proofs : provesF arrives ⟨3, 1⟩ three arrivesProof = false ∧
    provesF arrives ⟨2, 0⟩ three arrivesProof = false ∧ provesF cycle ⟨3, 0⟩ three arrivesProof = false ∧
    provesF each ⟨3, 0⟩ three arrivesProof = false := by decide +kernel

/-! ## A start or a step that fails -/

/-- The safety of a fair request comes first: 1 to 0 is no step of the spec, and 1 is no start. -/
theorem wrong_step_fails : UnsafeF subject "wrong_step" wrongStep.program.scope [at' 0, at' 1, at' 0] (.step ⟨3, 0⟩) :=
  unsafeF wrongStepBound kernel_rfl%
theorem wrong_start_fails : UnsafeF subject "wrong_start" wrongStart.program.scope [at' 0] (.start ⟨3, 0⟩) :=
  unsafeF wrongStartBound kernel_rfl%

theorem wrong_step_never {scope ks} (mem : ⟨3, 0⟩ ∈ ks) : ¬ SafeF subject "wrong_step" scope ks :=
  fun h => (exclusiveF_steps h wrong_step_fails).1 mem

/-- A lasso with such a step is no witness for the fairness. -/
theorem steps_first : brokenF wrongStep ⟨3, 0⟩ 0 sway = false ∧ brokenF wrongStart ⟨3, 0⟩ 0 sway = false := by
  decide +kernel

/-- A state that fails leaves no request that holds. The lasso does not go there, and breaks the clause. -/
theorem state_first_both : Fails "state_first" stateFirst ⟨3, 0⟩ 0 sway ∧
    ∀ scope ks, ¬ SafeF subject "state_first" scope ks := by
  refine ⟨violationF stateFirstBound kernel_rfl%, fun scope ks h => ?_⟩
  exact exclusiveC (safeC_of_safeS (safeS_of_safeR (safeR_of_safeF h)))
    (violationC (tr := [at' 2, at' 1, at' 0]) (f := .predicateFalse 0)
      (boundC_of_boundS (boundS_of_boundR (boundR_of_boundF stateFirstBound))) kernel_rfl%)

/-! ## Fairness that rules out a state, and faults -/

/-- `jump` is enabled at 1 and never taken. So the request does not hold, although nothing breaks it. -/
theorem trapped_open : ∀ k ks, k ∈ ks → ¬ SafeF subject "trapped" trapped.program.scope ks :=
  unclosedF (xs := [(at' 1, some (at' 0)), (at' 0, none)]) (v := at' 1) (p := stuckProof% "cases_trapped.cert.json")
    trappedBound kernel_rfl% (by simp) kernel_rfl%

/-- `faulty` divides by zero at the state 1 of the spec, which 2 maps to. -/
theorem faulty_goal_open : ∀ f ∈ faultyGoal.judged, ¬ faultyGoal.Holds f := by
  have bad : (faultyGoal.judged.all fun f => f.refined.imageOf (at' 2) == .ok (at' 1) &&
      !f.goals.fairness.answered (at' 1)) = true := kernel_rfl%
  intro f hf h
  have := List.all_eq_true.mp bad f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨a, image, answers⟩ := h.goals (at' 2)
    (witnessed_sound (xs := [(at' 2, some (at' 1)), (at' 1, some (at' 0)), (at' 0, none)]) kernel_rfl% _
      List.mem_cons_self)
  rw [image] at this
  have same : a = at' 1 := SourceSem.Res.ok.inj (by simpa using this.1)
  rw [Fairness.answered_iff.mpr (same ▸ answers)] at this
  cases this.2

theorem faulty_lassos : brokenF faultyGoal ⟨3, 0⟩ 0 sway = false ∧ brokenF faultyGoal ⟨3, 0⟩ 0 ends = false ∧
    brokenF faultyMap ⟨3, 0⟩ 0 sway = false ∧ opensAll faultyMap.whole = true ∧
    goodR faultyMap.whole three (at' 1) = false := by decide +kernel

/-! ## What stays open -/

/-- What becomes of each request, without the place of a gap. -/
def fate (c : FairContext) : List (Occurrence × String) := c.standings.map fun (k, a) => (k, match a with
  | .plain _ => "plain"
  | .selected _ => "selected"
  | .vacant _ => "vacant"
  | .constrained => "constrained"
  | .reduced => "reduced"
  | .unfair _ => "unfair"
  | .unsupported _ => "unsupported")

/-- **A domain that faults for one value, or has no end, gives no instance at all.** So nothing is cut off. -/
theorem domain_fates : fate faultyDomain = [(⟨3, 0⟩, "unsupported")] ∧ fate endless = [(⟨3, 0⟩, "unsupported")] ∧
    faultyDomain.judged.length = 0 ∧ endless.judged.length = 0 :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A view of the spec's fairness or of the model's, constraints and a symmetry. -/
theorem model_fates : fate viewed = [(⟨3, 0⟩, "unsupported")] ∧ fate viewedModel = [(⟨3, 0⟩, "unfair")] ∧
    fate constrained = [(⟨3, 0⟩, "constrained")] ∧
    fate reduced = [(⟨5, 0⟩, "reduced"), (⟨5, 1⟩, "reduced")] ∧
    fate several = [(⟨3, 0⟩, "selected"), (⟨3, 1⟩, "plain"), (⟨3, 2⟩, "selected")] :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem faulty_domain_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeF subject "faulty_domain" scope ks) ∧
    ∀ scope i l, ¬ ViolationF subject "faulty_domain" scope ⟨3, 0⟩ i l :=
  unjudgedF faultyDomainBound.1 (by decide +kernel)

theorem constrained_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeF subject "constrained" scope ks) ∧
    ∀ scope i l, ¬ ViolationF subject "constrained" scope ⟨3, 0⟩ i l :=
  unjudgedF constrainedBound.1 (by decide +kernel)

/-! ## Claims -/

def fairs (c : FairContext) : Fairs := ⟨c.standings, c.model.instances, c.model.vacant⟩

/-- The model has no property. -/
def arrivesT : TemporalContext := temporal% "cases.json" "arrives"

theorem arrives_claim : Claim subject "arrives" .Full [] none [(⟨3, 0⟩, .fair)] (fairs arrives) [] []
    (.holds [] [⟨3, 0⟩]) :=
  (kernel_rfl% : pendingOf subject "arrives" (.holds [] [⟨3, 0⟩]) = []) ▸
    claim (coverage := arrives.program.scope) kernel_rfl%
      ⟨safeT_of_safeR (c := arrivesT) ⟨kernel_rfl%, kernel_rfl%⟩ (safeR_of_safeF arrives_holds) (by simp),
        arrives_holds⟩

theorem cycle_claim : Claim subject "cycle" .Full [] none [(⟨3, 0⟩, .fair)] (fairs cycle) [] []
    (.refuted ⟨3, 0⟩ 0 sway) :=
  (kernel_rfl% : pendingOf subject "cycle" (.refuted ⟨3, 0⟩ 0 sway) = []) ▸
    claim (coverage := cycle.program.scope) kernel_rfl% cycle_fails

theorem claims_apart {scope scope' ks ks' ps ps' rs rs' fs fs' pending pending' as as' hs is}
    (a : Claim subject "cycle" scope ks ps rs fs pending as (.refuted ⟨3, 0⟩ 0 sway)) (mem : ⟨3, 0⟩ ∈ is) :
    ¬ Claim subject "cycle" scope' ks' ps' rs' fs' pending' as' (.holds hs is) := fun h => claim_exclusive h mem a

/-- **By its states alone the model is not `Full`**, nor with no request named. A step that fails says nothing of the
fairness. -/
theorem arrives_scopes :
    describes subject "arrives" (.Projected ("fairness", 2) [("refines", 3)]) [] none [(⟨3, 0⟩, .fair)] (fairs arrives)
      [] arrives.program.scope (.older (.states .safe)) = true ∧
    describes subject "arrives" .Full [] none [(⟨3, 0⟩, .fair)] (fairs arrives) [] arrives.program.scope
      (.older (.states .safe)) = false ∧
    describes subject "arrives" .Full [] none [(⟨3, 0⟩, .fair)] (fairs arrives) [] arrives.program.scope
      (.holds [] []) = false ∧
    describes subject "wrong_step" (.Projected ("fairness", 2) []) [] none [(⟨3, 0⟩, .fair)] (fairs wrongStep) []
      wrongStep.program.scope (.violation [at' 0, at' 1, at' 0] (.step ⟨3, 0⟩)) = true := by decide +kernel

/-- One request that holds, or fails, leaves the setting open, and the fairness with it. The one without fairness
holds with the states. -/
theorem several_scopes :
    describes subject "several" (.Projected ("fairness", 2) [("refines", 3)]) [] none
      [(⟨3, 0⟩, .fair), (⟨3, 1⟩, .selected), (⟨3, 2⟩, .fair)] (fairs several) [] several.program.scope
      (.holds [] [⟨3, 2⟩]) = true ∧
    describes subject "several" .Full [] none
      [(⟨3, 0⟩, .fair), (⟨3, 1⟩, .selected), (⟨3, 2⟩, .fair)] (fairs several) [] several.program.scope
      (.holds [] [⟨3, 2⟩]) = false ∧
    (pendingOf subject "several" (.holds [] [⟨3, 2⟩])).map (·.at_) = [⟨3, 0⟩] ∧
    (pendingOf subject "several" (.refuted ⟨3, 0⟩ 0 sway)).map (·.at_) = [⟨3, 1⟩, ⟨3, 2⟩] := by decide +kernel

/-- **A clause of the model without an instance keeps the fairness open**, though the request holds. The claim cannot
hide it either. A clause of the spec without one keeps the request open. -/
theorem nothing_scopes :
    describes subject "nothing_model" (.Projected ("fairness", 2) []) [] none [(⟨3, 0⟩, .fair)] (fairs nothingModel) []
      nothingModel.program.scope (.holds [] [⟨3, 0⟩]) = true ∧
    describes subject "nothing_model" .Full [] none [(⟨3, 0⟩, .fair)] (fairs nothingModel) []
      nothingModel.program.scope (.holds [] [⟨3, 0⟩]) = false ∧
    describes subject "nothing_model" .Full [] none [(⟨3, 0⟩, .fair)] { fairs nothingModel with vacant := [] } []
      nothingModel.program.scope (.holds [] [⟨3, 0⟩]) = false ∧
    describes subject "nothing_goal" (.Projected ("fairness", 2) [("refines", 3)]) [] none [(⟨3, 0⟩, .fair)]
      (fairs nothingGoal) [] nothingGoal.program.scope (.older (.states .safe)) = true := by decide +kernel

/-! ### With a property -/

def askedT : TemporalContext := temporal% "cases.json" "asked"

theorem asked_property : SafeT subject "asked" asked.program.scope [⟨5, 0⟩] :=
  holdsT (all := three) (p := proof% "cases_asked.temporal.json" "5.0") (c := askedT) ⟨kernel_rfl%, kernel_rfl%⟩
    (safeT_of_safeR (c := askedT) ⟨kernel_rfl%, kernel_rfl%⟩ (safeR_of_safeF asked_holds) (by simp)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

/-- The property and the request together leave nothing open, and each alone does. -/
theorem asked_claim : Claim subject "asked" .Full [] none [(⟨3, 0⟩, .fair)] (fairs asked) []
    [(⟨5, 0⟩, .selected [.live])] (.holds [⟨5, 0⟩] [⟨3, 0⟩]) :=
  (kernel_rfl% : pendingOf subject "asked" (.holds [⟨5, 0⟩] [⟨3, 0⟩]) = []) ▸
    claim (coverage := asked.program.scope) kernel_rfl% ⟨asked_property, asked_holds⟩

theorem asked_scopes :
    describes subject "asked" (.Projected ("fairness", 2) [("properties", 5)]) [] none [(⟨3, 0⟩, .fair)] (fairs asked)
      [(⟨5, 0⟩, .selected [.live])] asked.program.scope (.holds [] [⟨3, 0⟩]) = true ∧
    describes subject "asked" (.Projected ("fairness", 2) [("refines", 3)]) [] none [(⟨3, 0⟩, .fair)] (fairs asked)
      [(⟨5, 0⟩, .selected [.live])] asked.program.scope (.holds [⟨5, 0⟩] []) = true ∧
    describes subject "asked" (.Projected ("fairness", 2) [("refines", 3)]) [] none [(⟨3, 0⟩, .fair)] (fairs asked)
      [(⟨5, 0⟩, .selected [.live])] asked.program.scope (.older (.holds [⟨5, 0⟩])) = true := by decide +kernel

end F0.V11.FairRefineControls

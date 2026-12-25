import V11RefineQuote
import CanonicalQuote
import RefineStatementV11

/-!
# Ways a failing request could be hidden, misplaced or misnamed

Each is refuted for a model of `controls/refine/low.spock`, as `readR` reads it. The specs are in
`controls/refine/high.spock`. `controls/refine/run.py` compiles this beside the exported graph, and
compares each model with the Rust engine.
-/

namespace F0.V11.RefineControls
open RefineStatementV11
open F0.Canonical (Coverage)
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "low.json"

def at' (x : Int) : V := .con 0 [.int x]

/-- The step from `x` to `y`. -/
def step (x y : Int) : Edge := ⟨at' x, at' y⟩

/-- The states 0 to 4, last first. -/
def climb : List V := [at' 4, at' 3, at' 2, at' 1, at' 0]

def capped : RefineContext := refine% "low.json" "capped"
def illegal : RefineContext := refine% "low.json" "illegal"
def stutters : RefineContext := refine% "low.json" "stutters"
def twice : RefineContext := refine% "low.json" "twice"
def twiceIllegal : RefineContext := refine% "low.json" "twice_illegal"
def second : RefineContext := refine% "low.json" "second"
def first : RefineContext := refine% "low.json" "first"
def renamed : RefineContext := refine% "low.json" "renamed"
def oneFair : RefineContext := refine% "low.json" "one_fair"
def oneFairIllegal : RefineContext := refine% "low.json" "one_fair_illegal"
def noFairness : RefineContext := refine% "low.json" "no_fairness"
def excludedStart : RefineContext := refine% "low.json" "excluded_start"
def excludedStartBad : RefineContext := refine% "low.json" "excluded_start_bad"
def badStart : RefineContext := refine% "low.json" "bad_start"
def excludedStep : RefineContext := refine% "low.json" "excluded_step"
def excludedByStep : RefineContext := refine% "low.json" "excluded_step_by_step"
def unanswered : RefineContext := refine% "low.json" "unanswered"
def shared : RefineContext := refine% "low.json" "shared"
def undefined : RefineContext := refine% "low.json" "undefined"
def undefinedOutside : RefineContext := refine% "low.json" "undefined_outside"
def faultingBranch : RefineContext := refine% "low.json" "faulting_branch"
def faultingOutside : RefineContext := refine% "low.json" "faulting_outside"
def faultingStart : RefineContext := refine% "low.json" "faulting_start"
def undefinedSecond : RefineContext := refine% "low.json" "undefined_second"
def propertyFirst : RefineContext := refine% "low.json" "property_first"
def propertyHolds : RefineContext := refine% "low.json" "property_holds"
def invariantFirst : RefineContext := refine% "low.json" "invariant_first"
def early : RefineContext := refine% "low.json" "early"
def earlyStart : RefineContext := refine% "low.json" "early_start"
def earlyProperty : RefineContext := refine% "low.json" "early_property"
def earlyState : RefineContext := refine% "low.json" "early_state"
def earlyOutside : RefineContext := refine% "low.json" "early_outside"
def tooMany : RefineContext := refine% "low.json" "too_many"
def unsupported : RefineContext := refine% "low.json" "unsupported"
def ranged : RefineContext := refine% "low.json" "ranged"
def bare : RefineContext := refine% "low.json" "none"

/-- The context is what the finite route reads, under the scope of its states. -/
abbrev Bound (m : String) (c : RefineContext) : Prop := BoundR subject m .finite c.steps.context.base.scope c

theorem cappedBound : Bound "capped" capped := ⟨kernel_rfl%, rfl⟩
theorem illegalBound : Bound "illegal" illegal := ⟨kernel_rfl%, rfl⟩
theorem stuttersBound : Bound "stutters" stutters := ⟨kernel_rfl%, rfl⟩
theorem twiceBound : Bound "twice" twice := ⟨kernel_rfl%, rfl⟩
theorem twiceIllegalBound : Bound "twice_illegal" twiceIllegal := ⟨kernel_rfl%, rfl⟩
theorem secondBound : Bound "second" second := ⟨kernel_rfl%, rfl⟩
theorem firstBound : Bound "first" first := ⟨kernel_rfl%, rfl⟩
theorem renamedBound : Bound "renamed" renamed := ⟨kernel_rfl%, rfl⟩
theorem oneFairBound : Bound "one_fair" oneFair := ⟨kernel_rfl%, rfl⟩
theorem oneFairIllegalBound : Bound "one_fair_illegal" oneFairIllegal := ⟨kernel_rfl%, rfl⟩
theorem noFairnessBound : Bound "no_fairness" noFairness := ⟨kernel_rfl%, rfl⟩
theorem excludedStartBound : Bound "excluded_start" excludedStart := ⟨kernel_rfl%, rfl⟩
theorem excludedStartBadBound : Bound "excluded_start_bad" excludedStartBad := ⟨kernel_rfl%, rfl⟩
theorem badStartBound : Bound "bad_start" badStart := ⟨kernel_rfl%, rfl⟩
theorem excludedStepBound : Bound "excluded_step" excludedStep := ⟨kernel_rfl%, rfl⟩
theorem excludedByStepBound : Bound "excluded_step_by_step" excludedByStep := ⟨kernel_rfl%, rfl⟩
theorem unansweredBound : Bound "unanswered" unanswered := ⟨kernel_rfl%, rfl⟩
theorem sharedBound : Bound "shared" shared := ⟨kernel_rfl%, rfl⟩
theorem undefinedBound : Bound "undefined" undefined := ⟨kernel_rfl%, rfl⟩
theorem undefinedOutsideBound : Bound "undefined_outside" undefinedOutside := ⟨kernel_rfl%, rfl⟩
theorem faultingBranchBound : Bound "faulting_branch" faultingBranch := ⟨kernel_rfl%, rfl⟩
theorem faultingOutsideBound : Bound "faulting_outside" faultingOutside := ⟨kernel_rfl%, rfl⟩
theorem faultingStartBound : Bound "faulting_start" faultingStart := ⟨kernel_rfl%, rfl⟩
theorem undefinedSecondBound : Bound "undefined_second" undefinedSecond := ⟨kernel_rfl%, rfl⟩
theorem propertyFirstBound : Bound "property_first" propertyFirst := ⟨kernel_rfl%, rfl⟩
theorem propertyHoldsBound : Bound "property_holds" propertyHolds := ⟨kernel_rfl%, rfl⟩
theorem invariantFirstBound : Bound "invariant_first" invariantFirst := ⟨kernel_rfl%, rfl⟩
theorem earlyBound : Bound "early" early := ⟨kernel_rfl%, rfl⟩
theorem earlyStartBound : Bound "early_start" earlyStart := ⟨kernel_rfl%, rfl⟩
theorem earlyPropertyBound : Bound "early_property" earlyProperty := ⟨kernel_rfl%, rfl⟩
theorem earlyStateBound : Bound "early_state" earlyState := ⟨kernel_rfl%, rfl⟩
theorem earlyOutsideBound : Bound "early_outside" earlyOutside := ⟨kernel_rfl%, rfl⟩
theorem tooManyBound : Bound "too_many" tooMany := ⟨kernel_rfl%, rfl⟩
theorem unsupportedBound : Bound "unsupported" unsupported := ⟨kernel_rfl%, rfl⟩
theorem rangedBound : Bound "ranged" ranged := ⟨kernel_rfl%, rfl⟩
theorem bareBound : Bound "none" bare := ⟨kernel_rfl%, rfl⟩

/-! ## Models whose requests all hold -/

def uptoThree : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1)
  (.node (.node .leaf (at' 2) .leaf) (at' 3) .leaf)
def five : Tree := .node uptoThree (at' 4) .leaf

theorem capped_safe : SafeR subject "capped" .finite capped.steps.context.base.scope :=
  closedR (all := five) cappedBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem capped_claim : Claim subject "capped" .finite .Full [] none [(⟨3, 0⟩, .selected)]
    (pendingOf subject "capped" .finite .safe) .safe :=
  claim (coverage := capped.steps.context.base.scope) kernel_rfl% capped_safe

/-- Every step of the model is a stutter of the spec, also from 4, where the image stays put. -/
theorem stutters_safe : SafeR subject "stutters" .finite stutters.steps.context.base.scope :=
  closedR (all := five) stuttersBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- At the image of 4 the spec has no step. That is an answer and no fault. -/
theorem no_step_answers : capped.refined.map (·.look (at' 4)) = [.ok (at' 3, [])] := by decide +kernel

/-- As in the engine, a map may give an image outside the range that the spec declares. -/
theorem ranged_safe : SafeR subject "ranged" .finite ranged.steps.context.base.scope :=
  closedR (all := five) rangedBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-! ## An illegal step -/

theorem illegal_fails : ViolationR subject "illegal" .finite illegal.steps.context.base.scope climb
    (.step ⟨3, 0⟩) := violationR illegalBound kernel_rfl%

/-- The states alone are safe, so the request is all that fails. -/
theorem illegal_states : SafeS subject "illegal" illegal.steps.context.base.scope :=
  ⟨illegal.steps, boundS_of_boundR illegalBound, (StepContext.safe_nil rfl).mpr
    (closed_safe (all := five) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%))⟩

theorem illegal_never_safe {scope} : ¬ SafeR subject "illegal" .finite scope :=
  fun h => exclusiveR h illegal_fails

/-- A shorter trace, a trace that skips a state, one that starts later and one that goes on are none. -/
theorem illegal_traces :
    brokenR illegal [at' 3, at' 2, at' 1, at' 0] (.step ⟨3, 0⟩) = false ∧
    brokenR illegal [at' 4, at' 3, at' 1, at' 0] (.step ⟨3, 0⟩) = false ∧
    brokenR illegal [at' 4, at' 3] (.step ⟨3, 0⟩) = false ∧
    brokenR illegal (at' 4 :: climb) (.step ⟨3, 0⟩) = false ∧
    brokenR illegal climb (.start ⟨3, 0⟩) = false ∧ brokenR illegal [] (.step ⟨3, 0⟩) = false := by
  decide +kernel

/-! ## The same request twice -/

theorem twice_safe : SafeR subject "twice" .finite twice.steps.context.base.scope :=
  closedR (all := five) twiceBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- Both are in the claim. -/
theorem twice_claim : Claim subject "twice" .finite .Full [] none [(⟨3, 0⟩, .selected), (⟨3, 1⟩, .selected)]
    (pendingOf subject "twice" .finite .safe) .safe :=
  claim (coverage := twice.steps.context.base.scope) kernel_rfl% twice_safe

theorem twice_named {scope ks ps pending} :
    ¬ Claim subject "twice" .finite scope ks ps [(⟨3, 0⟩, .selected)] pending .safe := by
  intro h
  have := (claim_standings h twice_claim).2.2
  simp at this

/-- The first fails. The second would too, but nothing shows it, so it is open and so is the setting. -/
theorem twice_illegal_claim : Claim subject "twice_illegal" .finite (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .selected), (⟨3, 1⟩, .selected)]
    (pendingOf subject "twice_illegal" .finite (.refinementViolation climb (.step ⟨3, 0⟩)))
    (.refinementViolation climb (.step ⟨3, 0⟩)) :=
  claim (coverage := twiceIllegal.steps.context.base.scope) kernel_rfl% (violationR twiceIllegalBound kernel_rfl%)

theorem twice_illegal_open :
    (pendingOf subject "twice_illegal" .finite (.refinementViolation climb (.step ⟨3, 0⟩))).map (·.at_) =
      [⟨3, 1⟩] := kernel_rfl%

/-- The setting cannot be dropped while the second is open. -/
theorem twice_illegal_not_full {ks ps rs pending} : ¬ Claim subject "twice_illegal" .finite .Full ks ps rs
    pending (.refinementViolation climb (.step ⟨3, 0⟩)) := by
  intro h
  cases (claim_fixed h twice_illegal_claim).1

/-! ## Which request -/

/-- **Wrong occurrence.** The trace that fails the first of two equal requests is no failure of the second,
of another setting or of a start. -/
theorem wrong_occurrence {f} (h : twiceIllegal.Violation climb f) : f = .step ⟨3, 0⟩ :=
  h.named (by decide +kernel)

theorem wrong_occurrence_rejected :
    brokenR twiceIllegal climb (.step ⟨3, 1⟩) = false ∧ brokenR twiceIllegal climb (.step ⟨4, 0⟩) = false ∧
    brokenR second climb (.step ⟨3, 0⟩) = false ∧ brokenR first climb (.step ⟨3, 1⟩) = false := by
  decide +kernel

theorem second_fails : ViolationR subject "second" .finite second.steps.context.base.scope climb
    (.step ⟨3, 1⟩) := violationR secondBound kernel_rfl%

theorem first_fails : ViolationR subject "first" .finite first.steps.context.base.scope climb
    (.step ⟨3, 0⟩) := violationR firstBound kernel_rfl%

/-- The first request of `second` holds, but the claim has not shown that and leaves it open. -/
theorem second_claim : Claim subject "second" .finite (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .selected), (⟨3, 1⟩, .selected)]
    (pendingOf subject "second" .finite (.refinementViolation climb (.step ⟨3, 1⟩)))
    (.refinementViolation climb (.step ⟨3, 1⟩)) :=
  claim (coverage := second.steps.context.base.scope) kernel_rfl% second_fails

/-- Two maps that give the same images are two requests, each with the name that the source writes. -/
theorem renamed_source : (requests subject "renamed").map (·.map fun q =>
    (q.at_, q.written.map.segments.map (·.text), q.pending.mapping.name.text)) =
      .ok [(⟨3, 0⟩, ["State", "capped"], "capped"), (⟨3, 1⟩, ["State", "capped_too"], "capped_too")] :=
  kernel_rfl%

/-- The files say where the spec, the map and the spec's actions are declared. Both files have a `State`. -/
theorem renamed_files : (requests subject "renamed").map (·.map fun q =>
    [q.specFile, q.mapFile, q.initFile, q.nextFile]) =
      .ok (List.replicate 2 ["controls/refine/high.spock", "controls/refine/low.spock",
        "controls/refine/high.spock", "controls/refine/high.spock"]) := kernel_rfl%

/-! ## A fair spec -/

theorem one_fair_safe : SafeR subject "one_fair" .finite oneFair.steps.context.base.scope :=
  closedR (all := five) oneFairBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- The fair request stays open, and so does the setting. The Rust engine finds that it fails. -/
theorem one_fair_claim : Claim subject "one_fair" .finite (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .selected), (⟨3, 1⟩, .fair)] (pendingOf subject "one_fair" .finite .safe) .safe :=
  claim (coverage := oneFair.steps.context.base.scope) kernel_rfl% one_fair_safe

theorem one_fair_open : (pendingOf subject "one_fair" .finite .safe).map (·.at_) = [⟨3, 1⟩] := kernel_rfl%

theorem one_fair_not_full {ks ps rs pending} :
    ¬ Claim subject "one_fair" .finite .Full ks ps rs pending .safe := by
  intro h
  cases (claim_fixed h one_fair_claim).1

/-- A fair request before the one that fails does not move its place. -/
theorem one_fair_illegal_fails : ViolationR subject "one_fair_illegal" .finite
    oneFairIllegal.steps.context.base.scope climb (.step ⟨3, 1⟩) := violationR oneFairIllegalBound kernel_rfl%

/-- `fairness = []` is no fairness. -/
theorem no_fairness_selected : noFairness.standings = [(⟨3, 0⟩, .selected)] := by decide +kernel

/-! ## A spec without a meaning here -/

theorem unsupported_safe : SafeR subject "unsupported" .finite unsupported.steps.context.base.scope :=
  closedR (all := five) unsupportedBound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- It stays open with its reason, and the other request is judged. -/
theorem unsupported_open :
    (unsupported.standings.map fun (o, s) => (o, s matches .unsupported (.construct ..), s matches .selected)) =
      [(⟨3, 0⟩, true, false), (⟨3, 1⟩, false, true)] ∧
    (pendingOf subject "unsupported" .finite .safe).map (·.at_) = [⟨3, 0⟩] := by
  refine ⟨?_, kernel_rfl%⟩
  decide +kernel

/-! ## The route of the states -/

/-- By this route every request is open, so the claim is the one of the step statement. -/
theorem capped_states : Claim subject "capped" .states (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .unasked)] (pendingOf subject "capped" .states .safe) .safe :=
  claim (coverage := capped.steps.context.base.scope) kernel_rfl%
    ((safeR_states (qs := (requests subject "capped").toOption.getD []) kernel_rfl%).mpr
      (safeS_of_safeR capped_safe))

/-- It cannot pass for one that judged the request. -/
theorem capped_states_named {scope ks ps pending} :
    ¬ Claim subject "capped" .states scope ks ps [(⟨3, 0⟩, .selected)] pending .safe := by
  intro h
  have := (claim_standings h capped_states).2.2
  simp at this

/-- Nor does it hide a request that fails: the safe claim by this route does not say `Full`. -/
theorem illegal_states_claim : Claim subject "illegal" .states (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .unasked)] (pendingOf subject "illegal" .states .safe) .safe :=
  claim (coverage := illegal.steps.context.base.scope) kernel_rfl%
    ((safeR_states (qs := (requests subject "illegal").toOption.getD []) kernel_rfl%).mpr illegal_states)

/-! ## A start -/

theorem bad_start_fails : ViolationR subject "bad_start" .finite badStart.steps.context.base.scope [at' 1]
    (.start ⟨3, 0⟩) := violationR badStartBound kernel_rfl%

/-- **Excluded start.** The constraint excludes 9, and it still must map to a start of the spec. -/
theorem excluded_start_fails : ViolationR subject "excluded_start" .finite
    excludedStart.steps.context.base.scope [at' 9] (.start ⟨3, 0⟩) := violationR excludedStartBound kernel_rfl%

theorem excluded_start_out : at' 9 ∈ excludedStart.steps.context.base.starts ∧
    excludedStart.steps.context.lets none (at' 9) = .ok false ∧
    excludedStart.steps.context.passes [at' 9] = false := by decide +kernel

/-- The claim names the constraint, the request and the start outside. Nothing is left open. -/
theorem excluded_start_claim : Claim subject "excluded_start" .finite .Full [("constraints", 4)] none
    [(⟨3, 0⟩, .selected)]
    (pendingOf subject "excluded_start" .finite (.refinementViolation [at' 9] (.start ⟨3, 0⟩)))
    (.refinementViolation [at' 9] (.start ⟨3, 0⟩)) :=
  claim (coverage := excludedStart.steps.context.base.scope) kernel_rfl% excluded_start_fails

/-- An invariant that fails at the start comes first, for every request and every kind of failure. -/
theorem excluded_start_bad_first {rest f} : ¬ excludedStartBad.Violation (at' 9 :: rest) f :=
  RefineContext.invariant_first (by decide +kernel)

/-- One start of the spec faults. The other is the image, and that is no answer. -/
theorem faulting_start_unanswered {f} : faultingStart.opens (at' 0) = .fault ∧
    ¬ faultingStart.Violation [at' 0] f ∧ ¬ SafeR subject "faulting_start" .finite
      faultingStart.steps.context.base.scope := by
  have no : faultingStart.opens (at' 0) = .fault := by decide +kernel
  refine ⟨no, RefineContext.unanswered_start (by simp [no]), fun h => ?_⟩
  exact RefineContext.owed_start (v := at' 0) (by decide +kernel) (by rw [no]; nofun)
    ((safeR_iff faultingStartBound).mp h)

/-! ## A step to an excluded state -/

/-- Checks that a step is one that the search takes, after a trace. -/
theorem taken {s : StepContext} {before v w} (h : (legal s.context.base (v :: before) &&
    s.context.passes (v :: before) && mem w (legal.steps s.context.base v)) = true) : s.Takes ⟨v, w⟩ := by
  simp only [Bool.and_eq_true] at h
  exact ⟨path_within (legal_sound h.1.1).1 h.1.2, mem_steps h.2⟩

/-- **Excluded target.** The constraint excludes 4, and the step to it is illegal all the same. -/
theorem excluded_step_fails : ViolationR subject "excluded_step" .finite
    excludedStep.steps.context.base.scope climb (.step ⟨3, 0⟩) := violationR excludedStepBound kernel_rfl%

/-- The same with a step constraint, which stops the step and not the state. -/
theorem excluded_by_step_fails : ViolationR subject "excluded_step_by_step" .finite
    excludedByStep.steps.context.base.scope climb (.step ⟨3, 0⟩) := violationR excludedByStepBound kernel_rfl%

theorem excluded_out :
    excludedStep.steps.context.lets (some (at' 3)) (at' 4) = .ok false ∧
    excludedByStep.steps.context.lets (some (at' 3)) (at' 4) = .ok false ∧
    excludedStep.steps.context.passes climb = false ∧ excludedByStep.steps.context.passes climb = false := by
  decide +kernel

/-- The states within the constraints are safe, so the step outside is all that fails. -/
theorem excluded_step_states : SafeC subject "excluded_step" excludedStep.steps.context.base.scope ∧
    ¬ SafeR subject "excluded_step" .finite excludedStep.steps.context.base.scope :=
  ⟨safeC (all := uptoThree) (boundC_of_boundS (boundS_of_boundR excludedStepBound)) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%), fun h => exclusiveR h excluded_step_fails⟩

/-- A constraint that faults on the step comes first: no verdict, though the step is illegal. -/
theorem unanswered_first {f} : unanswered.moves (step 3 4) = .ok (some ⟨3, 0⟩) ∧
    ¬ unanswered.Violation climb f := by
  refine ⟨by decide +kernel, ?_⟩
  have no : unanswered.steps.context.lets (some (at' 3)) (at' 4) = .fault := by decide +kernel
  cases f with
  | start => exact id
  | step k =>
    intro (h : unanswered.BadStep _ _ _)
    obtain ⟨b, yes⟩ := h.settled.answered
    cases no.symm.trans yes

/-! ## A target that another step reaches -/

/-- **Shared target.** 4 is found from 1 by a legal step. The step from 2 is judged on its own. -/
theorem shared_fails : ViolationR subject "shared" .finite shared.steps.context.base.scope
    [at' 4, at' 2, at' 0] (.step ⟨3, 0⟩) := violationR sharedBound kernel_rfl%

theorem shared_other : shared.moves (step 1 4) = .ok none ∧ shared.moves (step 3 4) = .ok none ∧
    shared.steps.Takes (step 1 4) ∧ shared.steps.Takes (step 2 4) ∧
    ∀ f, ¬ shared.Violation [at' 4, at' 1, at' 0] f :=
  ⟨by decide +kernel, by decide +kernel, taken (before := [at' 0]) kernel_rfl%,
    taken (before := [at' 0]) kernel_rfl%, fun _ => RefineContext.unanswered (by
      have : shared.moves ⟨at' 1, at' 4⟩ = .ok none := by decide +kernel
      simp [this])⟩

/-! ## No answer -/

/-- What a fault anywhere on a step means: no failure of any request, and no safety. -/
theorem faulted {m c before v w} (bound : BoundR subject m .finite c.steps.context.base.scope c)
    (takes : c.steps.Takes ⟨v, w⟩) (no : c.moves ⟨v, w⟩ = .fault) :
    (∀ f, ¬ c.Violation (w :: v :: before) f) ∧ ∀ scope, ¬ SafeR subject m .finite scope := by
  refine ⟨fun f => RefineContext.unanswered (by simp [no]), fun scope => ?_⟩
  rintro ⟨d, hd, safe⟩
  cases Except.ok.inj (bound.1.symm.trans hd.1)
  exact RefineContext.owed_step takes (by rw [no]; nofun) safe

/-- **Undefined map.** The map divides by zero at 4. -/
theorem undefined_no_verdict : (∀ f, ¬ undefined.Violation climb f) ∧
    ∀ scope, ¬ SafeR subject "undefined" .finite scope :=
  faulted undefinedBound (taken (before := [at' 2, at' 1, at' 0]) kernel_rfl%) (by decide +kernel)

/-- That 4 is excluded does not help: the step to it has no answer. -/
theorem undefined_outside_no_verdict : undefinedOutside.steps.context.lets none (at' 4) = .ok false ∧
    (∀ f, ¬ undefinedOutside.Violation climb f) ∧
    ∀ scope, ¬ SafeR subject "undefined_outside" .finite scope :=
  ⟨by decide +kernel,
    faulted undefinedOutsideBound (taken (before := [at' 2, at' 1, at' 0]) kernel_rfl%) (by decide +kernel)⟩

/-- **Faulting alternative.** From 2 the spec steps to 3 and divides by zero in another branch. The step to
3 is among what it gives, and that is not enough. -/
theorem faulting_branch_matches : (faultingBranch.refined.map fun r =>
    match run r.table budget [] (.call r.next [.lit (at' 2)]) with
    | .done vs fault => (mem (at' 3) vs, fault)
    | .gap _ => (false, false)) = [(true, true)] := by decide +kernel

theorem faulting_branch_no_verdict : (∀ f, ¬ faultingBranch.Violation [at' 3, at' 2, at' 1, at' 0] f) ∧
    ∀ scope, ¬ SafeR subject "faulting_branch" .finite scope :=
  faulted faultingBranchBound (taken (before := [at' 1, at' 0]) kernel_rfl%) (by decide +kernel)

/-- The spec faults from the image of 3 alone, and 3 is excluded. No state within the constraints and no
step from one shows a fault of the spec, but the step to 3 still has no answer. -/
theorem faulting_outside_no_verdict :
    (∀ x ∈ [0, 1, 2], (faultingOutside.refined.map fun r => (r.look (at' x)) matches .ok _) = [true]) ∧
    (∀ f, ¬ faultingOutside.Violation [at' 3, at' 2, at' 1, at' 0] f) ∧
    ∀ scope, ¬ SafeR subject "faulting_outside" .finite scope :=
  ⟨by decide +kernel,
    faulted faultingOutsideBound (taken (before := [at' 1, at' 0]) kernel_rfl%) (by decide +kernel)⟩

/-- The first request fails on the step to 4, and the map of the second faults there. As in the engine, the
fault comes first. -/
theorem undefined_second_no_verdict : undefinedSecond.refined.map (·.moves (step 3 4)) = [.ok false, .fault] ∧
    (∀ f, ¬ undefinedSecond.Violation climb f) ∧
    ∀ scope, ¬ SafeR subject "undefined_second" .finite scope :=
  ⟨by decide +kernel,
    faulted undefinedSecondBound (taken (before := [at' 2, at' 1, at' 0]) kernel_rfl%) (by decide +kernel)⟩

/-- A set past the limit of the engine is a gap here. The engine has an error there. -/
theorem too_many_no_verdict : tooMany.opens (at' 0) = .gap (.frame "set budget") ∧
    (∀ f, ¬ tooMany.Violation [at' 0] f) ∧ ¬ tooMany.Safe := by
  have no : tooMany.opens (at' 0) = .gap (.frame "set budget") := by decide +kernel
  exact ⟨no, fun f => RefineContext.unanswered_start (by simp [no]),
    RefineContext.owed_start (v := at' 0) (by decide +kernel) (by rw [no]; nofun)⟩

/-! ## What comes first -/

/-- A step property that is false on the step comes first, and the request is open. -/
theorem property_first_claim : Claim subject "property_first" .finite (.Projected ("refines", 3) []) []
    (some ⟨4, ["never_four"]⟩) [(⟨3, 0⟩, .selected)]
    (pendingOf subject "property_first" .finite (.stepViolation climb (.stepPropertyFalse 0)))
    (.stepViolation climb (.stepPropertyFalse 0)) :=
  claim (coverage := propertyFirst.steps.context.base.scope) kernel_rfl%
    (violationS (boundS_of_boundR propertyFirstBound) kernel_rfl%)

theorem property_first {f} : propertyFirst.moves (step 3 4) = .ok (some ⟨3, 0⟩) ∧
    ¬ propertyFirst.Violation climb f :=
  ⟨by decide +kernel, RefineContext.property_first (by decide +kernel)⟩

/-- One that holds does not hide the request, and the claim names it. -/
theorem property_holds_claim : Claim subject "property_holds" .finite .Full [] (some ⟨4, ["rises"]⟩)
    [(⟨3, 0⟩, .selected)]
    (pendingOf subject "property_holds" .finite (.refinementViolation climb (.step ⟨3, 0⟩)))
    (.refinementViolation climb (.step ⟨3, 0⟩)) :=
  claim (coverage := propertyHolds.steps.context.base.scope) kernel_rfl%
    (violationR propertyHoldsBound kernel_rfl%)

theorem invariant_first {f} : invariantFirst.moves (step 3 4) = .ok (some ⟨3, 0⟩) ∧
    ¬ invariantFirst.Violation climb f :=
  ⟨by decide +kernel, RefineContext.invariant_first (by decide +kernel)⟩

/-- The state violation is the claim, and the request is open. -/
theorem invariant_first_claim : Claim subject "invariant_first" .finite (.Projected ("refines", 3) []) [] none
    [(⟨3, 0⟩, .selected)] (pendingOf subject "invariant_first" .finite (.violation climb (.predicateFalse 0)))
    (.violation climb (.predicateFalse 0)) :=
  claim (coverage := invariantFirst.steps.context.base.scope) kernel_rfl%
    (violationC (boundC_of_boundS (boundS_of_boundR invariantFirstBound)) kernel_rfl%)

/-! ## Something is wrong earlier

In each model the step from 3 to 4 is one that the request does not allow, and the trace to it has one other
thing wrong. So it is no counterexample, and each condition on the trace is needed. -/

theorem early_same : [early, earlyStart, earlyProperty, earlyState, earlyOutside].map (·.moves (step 3 4)) =
      List.replicate 5 (.ok (some ⟨3, 0⟩)) ∧
    [early, earlyStart, earlyProperty, earlyState, earlyOutside].map (·.steps.judge (step 3 4)) =
      List.replicate 5 (.ok none) := by decide +kernel

/-- An earlier step that the request does not allow. That one is the counterexample. -/
theorem early_step {f} : ¬ early.Violation climb f ∧ early.Violation [at' 2, at' 1, at' 0] (.step ⟨3, 0⟩) := by
  refine ⟨?_, brokenR_sound kernel_rfl%⟩
  cases f with
  | start => exact id
  | step k =>
    intro (h : early.BadStep _ _ _)
    have bad : early.moves ⟨at' 1, at' 2⟩ = .ok (some ⟨3, 0⟩) := by decide +kernel
    cases bad.symm.trans h.refines.2.1

/-- A start that maps to no start of the spec. -/
theorem early_start {f} : ¬ earlyStart.Violation [at' 4, at' 3, at' 2, at' 1] f ∧
    earlyStart.Violation [at' 1] (.start ⟨3, 0⟩) := by
  refine ⟨?_, brokenR_sound kernel_rfl%⟩
  cases f with
  | start => exact id
  | step k =>
    intro (h : earlyStart.BadStep _ _ _)
    have bad : earlyStart.opens (at' 1) = .ok (some ⟨3, 0⟩) := by decide +kernel
    cases bad.symm.trans h.refines.2.2

/-- A step that breaks a step property. -/
theorem early_property {f} : ¬ earlyProperty.Violation climb f ∧
    earlyProperty.steps.Violation [at' 2, at' 1, at' 0] (.stepPropertyFalse 0) := by
  refine ⟨?_, brokenS_sound kernel_rfl%⟩
  cases f with
  | start => exact id
  | step k =>
    intro (h : earlyProperty.BadStep _ _ _)
    have bad : earlyProperty.steps.judge ⟨at' 1, at' 2⟩ = .ok (some (.stepPropertyFalse 0)) := by decide +kernel
    cases bad.symm.trans h.quiet.2.1

/-- A state that breaks an invariant. -/
theorem early_state {f} : ¬ earlyState.Violation climb f ∧
    earlyState.steps.context.Violation [at' 2, at' 1, at' 0] (.predicateFalse 0) := by
  refine ⟨?_, broken_sound kernel_rfl%, kernel_rfl%⟩
  cases f with
  | start => exact id
  | step k =>
    intro (h : earlyState.BadStep _ _ _)
    have bad : earlyState.steps.context.base.diagnostic (at' 2) = .ok (some (.predicateFalse 0)) := by
      decide +kernel
    cases bad.symm.trans (h.clean (at' 2) (by simp))

/-- A state that the constraint excludes. Without it the trace is one of the model. -/
theorem early_outside {f} : ¬ earlyOutside.Violation climb f ∧
    legal earlyOutside.steps.context.base [at' 3, at' 2, at' 1, at' 0] = true := by
  refine ⟨?_, kernel_rfl%⟩
  cases f with
  | start => exact id
  | step k =>
    intro (h : earlyOutside.BadStep _ _ _)
    have bad : earlyOutside.steps.context.passes [at' 3, at' 2, at' 1, at' 0] = false := by decide +kernel
    cases bad.symm.trans h.admitted

/-- A trace that skips a state. -/
theorem early_gap {f} : ¬ illegal.Violation [at' 4, at' 3, at' 1, at' 0] f := by
  cases f with
  | start => exact id
  | step k =>
    intro (h : illegal.BadStep _ _ _)
    have bad : at' 3 ∉ illegal.steps.context.base.edges (at' 1) := by decide +kernel
    exact bad h.path.2

def uptoOne : Tree := .node .leaf (at' 0) (.node .leaf (at' 1) .leaf)

/-- **A safe model with a constraint.** The request holds up to the excluded state and on the step to it. -/
theorem early_outside_safe : SafeR subject "early_outside" .finite earlyOutside.steps.context.base.scope :=
  safeR (all := uptoOne) earlyOutsideBound
    (safeS_of_safeC (boundS_of_boundR earlyOutsideBound)
      (safeC (all := uptoOne) (boundC_of_boundS (boundS_of_boundR earlyOutsideBound)) kernel_rfl%
        (show Tree.every _ _ = true from kernel_rfl%)) fun e _ => StepContext.judge_nil rfl e)
    (insideC (all := uptoOne) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%)

theorem early_outside_claim : Claim subject "early_outside" .finite .Full [("constraints", 4)] none
    [(⟨3, 0⟩, .selected)] (pendingOf subject "early_outside" .finite .safe) .safe :=
  claim (coverage := earlyOutside.steps.context.base.scope) kernel_rfl% early_outside_safe

/-! ## Without requests -/

theorem bare_free : RefineFree subject "none" := refineFree_sound kernel_rfl%

/-- The proof of the step statement is the claim, by either route. -/
theorem bare_claim (route) : Claim subject "none" route .Full [] none [] [] .safe :=
  (claim_free bare_free).mpr ⟨rfl, rfl, .safe, rfl, by
    have open_ : SourceStatementV11.pendingOf subject "none" = [] := kernel_rfl%
    exact open_ ▸ StepStatementV11.claim (coverage := .full) kernel_rfl%
      ⟨bare.steps, boundS_of_boundR bareBound, (StepContext.safe_nil rfl).mpr
        (closed_safe (all := five) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%))⟩⟩

theorem bare_no_failure {route scope ks ps rs pending tr f} :
    ¬ Claim subject "none" route scope ks ps rs pending (.refinementViolation tr f) := by
  intro h
  obtain ⟨_, _, o, e, _⟩ := (claim_free bare_free).mp h
  cases o <;> cases e

/-! ## A set of states -/

/-- A set without 4 is not closed, one without the start does not open, and a state that is not among the
reached ones is checked too. -/
theorem wrong_sets : clean capped.steps.context.base uptoThree uptoThree = false ∧
    capped.steps.context.base.starts.all (Tree.node .leaf (at' 1) .leaf).has = false ∧
    (Tree.node .leaf (at' 3) .leaf).every (goodR illegal five) = false ∧
    opensAll badStart = false := by decide +kernel

end F0.V11.RefineControls

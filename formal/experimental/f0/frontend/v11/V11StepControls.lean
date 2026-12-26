import V11StepQuote
import V11Refuse
import CanonicalQuote
import StepStatementV11

/-!
# Ways a failing step could be hidden, misplaced or misnamed

Each is refuted for a model of `controls/step_props.spock`, as `readS` reads it. `controls.py` compiles
this beside the exported graph.
-/

namespace F0.V11.StepControls
open StepStatementV11
open SourceStatementV11 (pendingOf)
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "step_props.json"

/-- The scope of the state semantics. It omits the setting, and so lists it. -/
def unread : F0.Canonical.Coverage := .projected [("step_properties", 3)] []

def at' (x : Int) : V := .con 0 [.int x]

/-- The step from `x` to `y`. -/
def step (x y : Int) : Edge := ⟨at' x, at' y⟩

def climbs : StepContext := steps% "step_props.json" "climbs"
def still : StepContext := steps% "step_props.json" "still"
def outside : StepContext := steps% "step_props.json" "outside"
def outsideStep : StepContext := steps% "step_props.json" "outside_step"
def outsideHolds : StepContext := steps% "step_props.json" "outside_holds"
def shared : StepContext := steps% "step_props.json" "shared"
def falling : StepContext := steps% "step_props.json" "falling"
def ordered : StepContext := steps% "step_props.json" "ordered"
def faulting : StepContext := steps% "step_props.json" "faulting"
def faultFirst : StepContext := steps% "step_props.json" "fault_first"
def falseFirst : StepContext := steps% "step_props.json" "false_first"
def badState : StepContext := steps% "step_props.json" "bad_state"
def badOutside : StepContext := steps% "step_props.json" "bad_outside"
def unanswered : StepContext := steps% "step_props.json" "unanswered"
def badSource : StepContext := steps% "step_props.json" "bad_source"
def tooMany : StepContext := steps% "step_props.json" "too_many"
def manyLast : StepContext := steps% "step_props.json" "many_last"
def free : StepContext := steps% "step_props.json" "free"
def empty : StepContext := steps% "step_props.json" "empty"

theorem climbsBound : BoundS subject "climbs" unread climbs := ⟨kernel_rfl%, kernel_rfl%⟩
theorem stillBound : BoundS subject "still" unread still := ⟨kernel_rfl%, kernel_rfl%⟩
theorem outsideBound : BoundS subject "outside" unread outside := ⟨kernel_rfl%, kernel_rfl%⟩
theorem outsideStepBound : BoundS subject "outside_step" unread outsideStep :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem outsideHoldsBound : BoundS subject "outside_holds" unread outsideHolds :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem sharedBound : BoundS subject "shared" unread shared := ⟨kernel_rfl%, kernel_rfl%⟩
theorem fallingBound : BoundS subject "falling" unread falling := ⟨kernel_rfl%, kernel_rfl%⟩
theorem orderedBound : BoundS subject "ordered" unread ordered := ⟨kernel_rfl%, kernel_rfl%⟩
theorem faultingBound : BoundS subject "faulting" unread faulting := ⟨kernel_rfl%, kernel_rfl%⟩
theorem faultFirstBound : BoundS subject "fault_first" unread faultFirst :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem falseFirstBound : BoundS subject "false_first" unread falseFirst :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem badStateBound : BoundS subject "bad_state" unread badState := ⟨kernel_rfl%, kernel_rfl%⟩
theorem badOutsideBound : BoundS subject "bad_outside" unread badOutside :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem unansweredBound : BoundS subject "unanswered" unread unanswered :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem badSourceBound : BoundS subject "bad_source" unread badSource := ⟨kernel_rfl%, kernel_rfl%⟩
theorem tooManyBound : BoundS subject "too_many" unread tooMany := ⟨kernel_rfl%, kernel_rfl%⟩
theorem manyLastBound : BoundS subject "many_last" unread manyLast := ⟨kernel_rfl%, kernel_rfl%⟩
theorem freeBound : BoundS subject "free" .full free := ⟨kernel_rfl%, kernel_rfl%⟩
theorem emptyBound : BoundS subject "empty" unread empty := ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Models whose steps all hold -/

def uptoThree : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1)
  (.node (.node .leaf (at' 2) .leaf) (at' 3) .leaf)
def five : Tree := .node uptoThree (at' 4) .leaf

/-- The state half for a model without constraints. The steps are a check of their own. -/
theorem plain {m s} (bound : BoundS subject m unread s) (none : s.context.constraints = [])
    (starts : s.context.base.starts.all five.has = true) (body : Clean s.context.base five five)
    (steps : Held s five) : SafeS subject m unread := by
  refine safeS bound ⟨s.context, boundC_of_boundS bound, ?_⟩ (inside starts body) steps
  unfold Context.Safe
  rw [none]
  exact closed_safe starts body

theorem climbs_safe : SafeS subject "climbs" unread :=
  plain climbsBound rfl kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    (show Tree.every _ _ = true from kernel_rfl%)

/-! ### Testing a particular successor -/

def reaches : StepContext := steps% "step_props.json" "reaches"
def misses : StepContext := steps% "step_props.json" "misses"
def disabledTarget : StepContext := steps% "step_props.json" "disabled_target"
def lateFault : StepContext := steps% "step_props.json" "late_fault"

theorem reachesBound : BoundS subject "reaches" unread reaches := ⟨kernel_rfl%, kernel_rfl%⟩
theorem missesBound : BoundS subject "misses" unread misses := ⟨kernel_rfl%, kernel_rfl%⟩
theorem disabledTargetBound : BoundS subject "disabled_target" unread disabledTarget := ⟨kernel_rfl%, kernel_rfl%⟩
theorem lateFaultBound : BoundS subject "late_fault" unread lateFault := ⟨kernel_rfl%, kernel_rfl%⟩

theorem reaches_safe : SafeS subject "reaches" unread :=
  plain reachesBound rfl kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    (show Tree.every _ _ = true from kernel_rfl%)

/-- An enabled action can miss the requested target. -/
theorem misses_found : ViolationS subject "misses" unread [at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS missesBound kernel_rfl%

/-- The target is evaluated even if the action gives no state. -/
theorem target_fault : ViolationS subject "disabled_target" unread [at' 1, at' 0] (.stepPropertyFault 0) :=
  violationS disabledTargetBound kernel_rfl%

/-- Spock stops after the first match here. The exhaustive reader withholds a verdict on the later fault. -/
theorem later_fault_gap : (lateFault.judge (step 0 1) matches .gap _) = true := by decide +kernel

/-- Action targets use value equality even for scalar floats. -/
def floatNan : StepContext := steps% "step_props.json" "float_nan"
def floatZero : StepContext := steps% "step_props.json" "float_zero"
def floatTargets : StepContext := steps% "step_props.json" "float_targets"

theorem floatNanBound : BoundS subject "float_nan" unread floatNan := ⟨kernel_rfl%, kernel_rfl%⟩
theorem floatZeroBound : BoundS subject "float_zero" unread floatZero := ⟨kernel_rfl%, kernel_rfl%⟩
theorem floatTargetsBound : BoundS subject "float_targets" unread floatTargets := ⟨kernel_rfl%, kernel_rfl%⟩

theorem nan_matches : ViolationS subject "float_nan" unread [at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS floatNanBound kernel_rfl%

theorem signed_zeros_differ : ViolationS subject "float_zero" unread [at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS floatZeroBound kernel_rfl%

/-- Ordinary float comparisons in the very same expression still use IEEE equality. -/
theorem float_targets_safe : SafeS subject "float_targets" unread :=
  plain floatTargetsBound rfl kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    (show Tree.every _ _ = true from kernel_rfl%)

/-! ### Stutter -/

/-- 4 steps to itself. One property is false there and the other faults, and neither is asked. -/
theorem still_safe : SafeS subject "still" unread :=
  plain stillBound rfl kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    (show Tree.every _ _ = true from kernel_rfl%)

theorem stutter_taken : still.Takes (step 4 4) := by
  refine ⟨.step (.step (.start (v := at' 0) ?_ ?_) (w := at' 1) ?_ ?_) ?_ ?_, ?_⟩ <;> decide +kernel

/-- Asked about that step, each would fail. -/
theorem stutter_asked :
    still.judge (step 4 4) = .ok none ∧
    still.table.scan (step 4 4) still.properties = .ok (some (.stepPropertyFalse 0)) ∧
    still.table.scan (step 4 4) (still.properties.drop 1) = .ok (some (.stepPropertyFault 1)) := by
  decide +kernel

theorem stutter_no_witness {f} : ¬ still.Violation [at' 4, at' 4, at' 1, at' 0] f :=
  StepContext.exclusive (s := still) (by
    obtain ⟨s, b, safe⟩ := still_safe
    cases Except.ok.inj (b.1.symm.trans stillBound.1)
    exact safe)

/-! ### Excluded target -/

/-- The step from 3 leads outside and is judged. -/
theorem outside_holds_safe : SafeS subject "outside_holds" unread :=
  have first : startsC outsideHolds.context uptoThree = true := kernel_rfl%
  have body : CleanC outsideHolds.context uptoThree uptoThree :=
    show Tree.every _ _ = true from kernel_rfl%
  safeS outsideHoldsBound (safeC (boundC_of_boundS outsideHoldsBound) first body) (insideC first body)
    (show Tree.every _ _ = true from kernel_rfl%)

/-- The constraint does not admit 4, and the step to it is a counterexample. -/
theorem outside_found :
    ViolationS subject "outside" unread [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS outsideBound kernel_rfl%

theorem outside_step_found :
    ViolationS subject "outside_step" unread [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS outsideStepBound kernel_rfl%

/-- `passes` asks that every step be admitted, so it refuses both traces. The trace before the last
step passes. -/
theorem outside_not_passed :
    outside.context.passes [at' 4, at' 1, at' 0] = false ∧
    outside.context.passes [at' 1, at' 0] = true ∧
    outside.context.lets (some (at' 1)) (at' 4) = .ok false ∧
    outsideStep.context.passes [at' 4, at' 1, at' 0] = false ∧
    outsideStep.context.passes [at' 1, at' 0] = true ∧
    outsideStep.context.lets (some (at' 1)) (at' 4) = .ok false := by decide +kernel

/-- The states alone are safe. Only the steps are not. -/
theorem outside_states : SafeC subject "outside" unread ∧ ¬ SafeS subject "outside" unread :=
  ⟨safeC (boundC_of_boundS outsideBound) (all := uptoThree) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%), fun s => exclusiveS s outside_found⟩

/-- A trace may not go on from an excluded state. -/
theorem outside_no_further {f} : brokenS outside [at' 4, at' 4, at' 1, at' 0] f = false := by
  cases f <;> rfl

/-! ### Two steps to one state -/

/-- 4 is found from 1, by a step that holds. The step from 2 still fails. -/
theorem shared_found :
    ViolationS subject "shared" unread [at' 4, at' 2, at' 0] (.stepPropertyFalse 0) :=
  violationS sharedBound kernel_rfl%

/-- The target alone decides nothing: the trace must have the source that fails. -/
theorem shared_source :
    shared.judge (step 1 4) = .ok none ∧ shared.judge (step 3 4) = .ok none ∧
    shared.judge (step 2 4) = .ok (some (.stepPropertyFalse 0)) ∧
    brokenS shared [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) = false ∧
    brokenS shared [at' 4, at' 3, at' 0] (.stepPropertyFalse 0) = false := by decide +kernel

/-- The states are closed and clean, and the check of the steps fails at 2 and nowhere else. -/
theorem shared_not_held :
    clean shared.context.base five five = true ∧ five.every shared.heldAt = false ∧
    [0, 1, 2, 3, 4].map (fun x => shared.heldAt (at' x)) = [true, true, false, true, true] := by
  decide +kernel

theorem shared_no_safe : ¬ SafeS subject "shared" unread := fun s => exclusiveS s shared_found

/-! ### Swapped arguments -/

/-- The source is `self` and the target is the argument. -/
theorem swapped :
    climbs.judge (step 1 4) = .ok none ∧
    climbs.judge (step 4 1) = .ok (some (.stepPropertyFalse 0)) ∧
    falling.judge (step 0 1) = .ok (some (.stepPropertyFalse 0)) ∧
    falling.judge (step 1 0) = .ok none := by decide +kernel

theorem falling_found :
    ViolationS subject "falling" unread [at' 1, at' 0] (.stepPropertyFalse 0) :=
  violationS fallingBound kernel_rfl%

/-- The step that fails turned round is no step of the model, and neither is a trace first state first.
The property is false of the pair in both. -/
theorem swapped_trace :
    brokenS climbs [at' 1, at' 4, at' 1, at' 0] (.stepPropertyFalse 0) = false ∧
    brokenS falling [at' 0, at' 1] (.stepPropertyFalse 0) = false := by decide +kernel

/-! ### Slots -/

theorem ordered_found :
    ViolationS subject "ordered" unread [at' 4, at' 1, at' 0] (.stepPropertyFalse 2) ∧
    ViolationS subject "ordered" unread [at' 4, at' 2, at' 0] (.stepPropertyFalse 1) :=
  ⟨violationS orderedBound kernel_rfl%, violationS orderedBound kernel_rfl%⟩

/-- A witness names the first property that does not hold. On the step from 2 the third is false as
well, and naming it is refused. So is a slot that the list does not have. -/
theorem wrong_slot :
    [0, 1, 3].all (fun i => !brokenS ordered [at' 4, at' 1, at' 0] (.stepPropertyFalse i)) = true ∧
    [0, 2, 3].all (fun i => !brokenS ordered [at' 4, at' 2, at' 0] (.stepPropertyFalse i)) = true := by
  decide +kernel

theorem wrong_slot_no_violation :
    ¬ ordered.Violation [at' 4, at' 2, at' 0] (.stepPropertyFalse 2) := by
  intro w
  have := w.fails
  rw [show ordered.judge ⟨at' 2, at' 4⟩ = .ok (some (.stepPropertyFalse 1)) by decide +kernel] at this
  cases this

/-- Slot 0 of a state is not slot 0 of a step. No state of this model fails. -/
theorem state_slot {tr} : ¬ ViolationC subject "ordered" unread tr (.predicateFalse 0) := by
  refine exclusiveC ⟨ordered.context, boundC_of_boundS orderedBound, ?_⟩
  exact closed_safe (p := ordered.context.base) (all := five) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%)

/-! ### False, fault and gap -/

theorem faulting_found :
    ViolationS subject "faulting" unread [at' 4, at' 3, at' 0] (.stepPropertyFault 0) :=
  violationS faultingBound kernel_rfl%

/-- One is never reported as the other. -/
theorem false_not_fault :
    brokenS faulting [at' 4, at' 3, at' 0] (.stepPropertyFalse 0) = false ∧
    brokenS shared [at' 4, at' 2, at' 0] (.stepPropertyFault 0) = false := by decide +kernel

/-- As in the engine, the list decides which comes first. Neither kind goes before the other. -/
theorem first_listed :
    faultFirst.judge (step 3 4) = .ok (some (.stepPropertyFault 0)) ∧
    falseFirst.judge (step 3 4) = .ok (some (.stepPropertyFalse 0)) := by decide +kernel

/-- Past the limit of the engine there is no verdict on the step, in either direction. -/
theorem gap_silent :
    (tooMany.judge (step 0 1) matches .gap _) = true ∧
    (manyLast.judge (step 1 4) matches .gap _) = true ∧
    manyLast.table.scan (step 1 4) (manyLast.properties.take 1) = .ok (some (.stepPropertyFalse 0)) := by
  decide +kernel

theorem gap_no_safe : ¬ SafeS subject "too_many" unread := by
  rintro ⟨s, b, safe⟩
  cases Except.ok.inj (b.1.symm.trans tooManyBound.1)
  refine StepContext.owed (e := step 0 1) ⟨.start ?_ ?_, ?_⟩ ?_ safe <;> decide +kernel

/-- A property that is false beside one with a gap is not reported. That withholds a failure, and
gives no false one. -/
theorem gap_no_violation {before f} : ¬ manyLast.Violation (at' 4 :: at' 1 :: before) f := by
  intro w
  have := w.fails
  have gap : (manyLast.judge ⟨at' 1, at' 4⟩ matches .ok (some _)) = false := by decide +kernel
  rw [this] at gap
  cases gap

/-! ### What comes before a property -/

/-- 4 breaks the invariant and the step to it breaks the property. The state is reported. -/
theorem invariant_reported :
    ViolationC subject "bad_state" unread [at' 4, at' 1, at' 0] (.predicateFalse 0) :=
  violationC (boundC_of_boundS badStateBound) kernel_rfl%

/-- The property is false of both steps, admitted and excluded, and the check still refuses them. -/
theorem invariant_refused :
    badState.judge (step 1 4) = .ok (some (.stepPropertyFalse 0)) ∧
    brokenS badState [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) = false ∧
    badOutside.judge (step 1 4) = .ok (some (.stepPropertyFalse 0)) ∧
    brokenS badOutside [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) = false := by decide +kernel

theorem invariant_only {before f} : ¬ badState.Violation (at' 4 :: before) f :=
  StepContext.invariant_first (by decide +kernel)

/-- The same if the constraint excludes 4. Then there is no trace of either kind, and still no safety. -/
theorem invariant_outside {before f} :
    ¬ badOutside.Violation (at' 4 :: before) f ∧ ¬ SafeS subject "bad_outside" unread := by
  refine ⟨StepContext.invariant_first (by decide +kernel), fun s => ?_⟩
  obtain ⟨c, b, safe⟩ := safeC_of_safeS s
  cases Except.ok.inj (b.1.symm.trans (boundC_of_boundS badOutsideBound).1)
  refine hidden_step (c := badOutside.context) (v := at' 1) (w := at' 4) ?_
    (.step (.start (v := at' 0) ?_ ?_) ?_ ?_) ?_ ?_ ?_ safe <;> decide +kernel

/-- The property is false of the step from 3, and the constraint faults on it first. -/
theorem constraint_first :
    unanswered.judge (step 3 4) = .ok (some (.stepPropertyFalse 0)) ∧
    unanswered.context.lets (some (at' 3)) (at' 4) = .fault ∧
    brokenS unanswered [at' 4, at' 3, at' 0] (.stepPropertyFalse 0) = false := by decide +kernel

theorem constraint_no_violation {before f} : ¬ unanswered.Violation (at' 4 :: at' 3 :: before) f := by
  intro w
  obtain ⟨b, k⟩ := w.settled.answered
  rw [show unanswered.context.lets (some (at' 3)) (at' 4) = .fault by decide +kernel] at k
  cases k

/-! ### Traces -/

/-- A state is missing, the start is missing, there is no step, or an earlier step fails already. -/
theorem trace_refused :
    brokenS outside [at' 4, at' 0] (.stepPropertyFalse 0) = false ∧
    brokenS outside [at' 4, at' 1] (.stepPropertyFalse 0) = false ∧
    brokenS outside [at' 4] (.stepPropertyFalse 0) = false ∧
    brokenS outside [] (.stepPropertyFalse 0) = false ∧
    falling.judge (step 1 4) = .ok (some (.stepPropertyFalse 0)) ∧
    brokenS falling [at' 4, at' 1, at' 0] (.stepPropertyFalse 0) = false := by decide +kernel

/-- The check only refuses to say. These two traces are no violation, by what a violation is. The step
from 0 to 1 fails already, so the one from 1 to 4 is not the first. -/
theorem earlier_step {f} : ¬ falling.Violation [at' 4, at' 1, at' 0] f := by
  intro w
  have := w.quiet.1
  rw [show falling.judge ⟨at' 0, at' 1⟩ = .ok (some (.stepPropertyFalse 0)) by decide +kernel] at this
  cases this

/-- 1 breaks the invariant, so a trace may not go through it. The step from 2 is a counterexample. -/
theorem earlier_state {f} : ¬ badSource.Violation [at' 4, at' 1, at' 0] f ∧
    badSource.Violation [at' 4, at' 2, at' 0] (.stepPropertyFalse 0) := by
  refine ⟨fun w => ?_, brokenS_sound kernel_rfl%⟩
  have := w.clean (at' 1) (by simp)
  rw [show badSource.context.base.diagnostic (at' 1) = .ok (some (.predicateFalse 0)) by
    decide +kernel] at this
  cases this

/-! ## The program is that of the source -/

/-- What `listing` makes of a model of `subject` whose step property setting has the value of another
setting. The validator refuses such a source before `listing` sees it, so this goes around it. -/
def relisted (m key : String) : Except String (Option Listing) :=
  match prepare subject m with
  | .error e => .error e
  | .ok (p, _) =>
    match p.view.metadata.excluded.find? (isStepSetting ·.1),
        p.view.metadata.checked.find? (sets [key] ·.1) with
    | some (.set k _ s, i), some (.set _ v _, _) =>
      listing { p with view := { p.view with metadata :=
        { p.view.metadata with excluded := [(.set k v s, i)] } } } m
    | _, _ => .error "no such setting"

/-- `listing` checks each signature itself: it takes a predicate of two states and refuses one of a
single state. -/
theorem listing_checks :
    relisted "outside_step" "step_constraints" = .ok (some ⟨3, ["never_four"]⟩) ∧
    relisted "climbs" "invariants" = .error "method signature" ∧
    relisted "outside" "constraints" = .error "method signature" :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Leaving a property out, putting them in another order or running another function gives something
that `readS` does not. -/
theorem properties_bound :
    readS subject "ordered" ≠ .ok { ordered with properties := [] } ∧
    readS subject "ordered" ≠ .ok { ordered with properties := ordered.properties.reverse } ∧
    readS subject "ordered" ≠ .ok { ordered with
      properties := ordered.properties.map fun k => { k with pred := climbs.properties.length } } := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    exact absurd (congrArg (·.properties.map (·.pred)) (Except.ok.inj (orderedBound.1.symm.trans h)))
      (by decide +kernel)

/-! ## Claims -/

/-- `Full`: the setting is no omission here. -/
theorem climbs_claim : Claim subject "climbs" .Full [] (some ⟨3, ["rises"]⟩)
    (pendingOf subject "climbs") .safe :=
  claim (coverage := unread) kernel_rfl% climbs_safe

theorem outside_claim : Claim subject "outside" .Full [("constraints", 4)] (some ⟨3, ["never_four"]⟩)
    (pendingOf subject "outside") (.stepViolation [at' 4, at' 1, at' 0] (.stepPropertyFalse 0)) :=
  claim (coverage := unread) kernel_rfl% outside_found

/-- The older claim about the same model still holds, and says that it leaves the setting out. -/
theorem outside_older : SourceStatementV11.Claim subject "outside"
    (.Projected ("step_properties", 3) []) [("constraints", 4)] (pendingOf subject "outside") .safe :=
  SourceStatementV11.claim (coverage := unread) kernel_rfl% outside_states.1

theorem outside_never_safe {scope ks ps pending} :
    ¬ Claim subject "outside" scope ks ps pending .safe := by
  intro h
  cases claim_exclusive h outside_claim

theorem ordered_claim : Claim subject "ordered" .Full []
    (some ⟨3, ["rises", "not_from_two", "never_four"]⟩) (pendingOf subject "ordered")
    (.stepViolation [at' 4, at' 2, at' 0] (.stepPropertyFalse 1)) :=
  claim (coverage := unread) kernel_rfl% ordered_found.2

/-- No claim can leave the setting out, list it as an omission, move it, or drop, rename or reorder an
entry. -/
theorem setting_named {scope ks pending out} :
    ¬ Claim subject "ordered" scope ks none pending out ∧
    ¬ Claim subject "ordered" scope ks (some ⟨4, ["rises", "not_from_two", "never_four"]⟩) pending out ∧
    ¬ Claim subject "ordered" scope ks (some ⟨3, ["rises", "never_four"]⟩) pending out ∧
    ¬ Claim subject "ordered" scope ks (some ⟨3, ["not_from_two", "rises", "never_four"]⟩) pending out ∧
    ¬ Claim subject "ordered" (.Projected ("step_properties", 3) []) ks
      (some ⟨3, ["rises", "not_from_two", "never_four"]⟩) pending out := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · cases (claim_fixed h ordered_claim).2.2.1
  · have := (claim_fixed h ordered_claim).2.2.1
    simp at this
  · have := (claim_fixed h ordered_claim).2.2.1
    simp at this
  · have := (claim_fixed h ordered_claim).2.2.1
    simp at this
  · cases (claim_fixed h ordered_claim).1

/-! ## Without step properties -/

theorem free_free : StepFree subject "free" := stepFree_sound kernel_rfl%

theorem free_states : SafeC subject "free" .full :=
  safeC_of_safe (safe (p := free.context.base) (all := five) ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%))

/-- The older proof is the claim. -/
theorem free_claim : Claim subject "free" .Full [] none (pendingOf subject "free") .safe :=
  (claim_free free_free).mpr ⟨rfl, .safe, rfl,
    SourceStatementV11.claim (coverage := .full) kernel_rfl% free_states⟩

theorem free_no_step {scope ks ps pending tr f} :
    ¬ Claim subject "free" scope ks ps pending (.stepViolation tr f) := by
  intro h
  obtain ⟨_, o, e, _⟩ := (claim_free free_free).mp h
  cases o <;> cases e

/-- An empty list owes nothing. The claim still says that the source sets it, and where. -/
theorem empty_claim : Claim subject "empty" .Full [] (some ⟨3, []⟩) (pendingOf subject "empty") .safe :=
  claim (coverage := unread) kernel_rfl% (plain emptyBound rfl kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) (show Tree.every _ _ = true from kernel_rfl%))

theorem empty_named {scope ks pending out} : ¬ Claim subject "empty" scope ks none pending out := by
  intro h
  cases (claim_fixed h empty_claim).2.2.1

end F0.V11.StepControls

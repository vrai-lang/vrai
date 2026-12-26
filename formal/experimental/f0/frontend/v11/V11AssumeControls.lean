import V11AssumeQuote
import V11AssumeCert
import CanonicalQuote
import AssumeStatementV11

/-!
# Ways a failing assumption could be hidden, misplaced or misnamed

Each is refuted for a model of `controls/assume/assume.spock` or `linked.spock`, as `readA` reads it.
`controls/assume/run.py` compiles this beside the exported graphs, and compares each model with the Rust engine.
-/

namespace F0.V11.AssumeControls
open AssumeStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "assume.json"
def linked : Surface.Graph := inputGraph% "linked.json"

def checked : AssumeContext := assume% "assume.json" "checked"
def repeated : AssumeContext := assume% "assume.json" "repeated"
def falseFirst : AssumeContext := assume% "assume.json" "false_first"
def falseThird : AssumeContext := assume% "assume.json" "false_third"
def falseTwice : AssumeContext := assume% "assume.json" "false_twice"
def faultFirst : AssumeContext := assume% "assume.json" "fault_first"
def faultSecond : AssumeContext := assume% "assume.json" "fault_second"
def faultOverflow : AssumeContext := assume% "assume.json" "fault_overflow"
def faultChoose : AssumeContext := assume% "assume.json" "fault_choose"
def faultKey : AssumeContext := assume% "assume.json" "fault_key"
def pastBudget : AssumeContext := assume% "assume.json" "past_budget"
def pastLimit : AssumeContext := assume% "assume.json" "past_limit"
def pastRange : AssumeContext := assume% "assume.json" "past_range"
def beforeLimit : AssumeContext := assume% "assume.json" "false_before_limit"
def derived : AssumeContext := assume% "assume.json" "derived"
def derivedList : AssumeContext := assume% "assume.json" "derived_list"
def single : AssumeContext := assume% "assume.json" "single"
def quantified : AssumeContext := assume% "assume.json" "quantified"
def expectsOk : AssumeContext := assume% "assume.json" "expects_ok"
def expectsFalse : AssumeContext := assume% "assume.json" "expects_false"
def across : AssumeContext := assume% "linked.json" "across"
def acrossFalse : AssumeContext := assume% "linked.json" "across_false"

theorem checkedBound : readA subject "checked" = .ok checked := kernel_rfl%
theorem repeatedBound : readA subject "repeated" = .ok repeated := kernel_rfl%
theorem falseFirstBound : readA subject "false_first" = .ok falseFirst := kernel_rfl%
theorem falseThirdBound : readA subject "false_third" = .ok falseThird := kernel_rfl%
theorem falseTwiceBound : readA subject "false_twice" = .ok falseTwice := kernel_rfl%
theorem faultFirstBound : readA subject "fault_first" = .ok faultFirst := kernel_rfl%
theorem faultSecondBound : readA subject "fault_second" = .ok faultSecond := kernel_rfl%
theorem faultOverflowBound : readA subject "fault_overflow" = .ok faultOverflow := kernel_rfl%
theorem faultChooseBound : readA subject "fault_choose" = .ok faultChoose := kernel_rfl%
theorem faultKeyBound : readA subject "fault_key" = .ok faultKey := kernel_rfl%
theorem pastBudgetBound : readA subject "past_budget" = .ok pastBudget := kernel_rfl%
theorem pastLimitBound : readA subject "past_limit" = .ok pastLimit := kernel_rfl%
theorem pastRangeBound : readA subject "past_range" = .ok pastRange := kernel_rfl%
theorem beforeLimitBound : readA subject "false_before_limit" = .ok beforeLimit := kernel_rfl%
theorem derivedBound : readA subject "derived" = .ok derived := kernel_rfl%
theorem derivedListBound : readA subject "derived_list" = .ok derivedList := kernel_rfl%
theorem singleBound : readA subject "single" = .ok single := kernel_rfl%
theorem quantifiedBound : readA subject "quantified" = .ok quantified := kernel_rfl%
theorem expectsOkBound : readA subject "expects_ok" = .ok expectsOk := kernel_rfl%
theorem expectsFalseBound : readA subject "expects_false" = .ok expectsFalse := kernel_rfl%
theorem acrossBound : readA linked "across" = .ok across := kernel_rfl%
theorem acrossFalseBound : readA linked "across_false" = .ok acrossFalse := kernel_rfl%

/-! ## All true -/

def checkedLines : List Line :=
  [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "also", .holds⟩, ⟨⟨3, 2⟩, "low", .holds⟩, ⟨⟨3, 3⟩, "guarded", .holds⟩,
    ⟨⟨3, 4⟩, "colors", .holds⟩, ⟨⟨3, 5⟩, "longest", .holds⟩]

theorem checked_checked : AssumeA subject "checked" .assumptionsChecked :=
  assumeA (ev := checkedLines) checkedBound kernel_rfl%

theorem checked_claim : Claim subject "checked" [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "also"), (⟨3, 2⟩, "low"),
    (⟨3, 3⟩, "guarded"), (⟨3, 4⟩, "colors"), (⟨3, 5⟩, "longest")] [] .assumptionsChecked :=
  claim checkedBound kernel_rfl% checked_checked

/-- A name that is there three times is three assumptions, each with a place of its own. -/
theorem repeated_claim : Claim subject "repeated"
    [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "yes"), (⟨3, 2⟩, "also"), (⟨3, 3⟩, "yes")] [] .assumptionsChecked :=
  claim repeatedBound kernel_rfl% (assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "yes", .holds⟩,
    ⟨⟨3, 2⟩, "also", .holds⟩, ⟨⟨3, 3⟩, "yes", .holds⟩]) repeatedBound kernel_rfl%)

/-- No claim lists the name once. -/
theorem repeated_not_once {out} : ¬ Claim subject "repeated" [(⟨3, 0⟩, "yes"), (⟨3, 2⟩, "also")] [] out :=
  fun h => absurd (claim_fixed h repeated_claim).1 (by decide)

theorem single_claim : Claim subject "single" [(⟨3, 0⟩, "yes")] [] .assumptionsChecked :=
  claim singleBound kernel_rfl% (assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩]) singleBound kernel_rfl%)

/-- The functions and the constant come from another file. -/
theorem across_claim : Claim linked "across"
    [(⟨2, 0⟩, "controls/assume/facts.spock#limit_is_small"), (⟨2, 1⟩, "doubles")] [] .assumptionsChecked :=
  claim acrossBound kernel_rfl% (assumeA (ev := [⟨⟨2, 0⟩, "controls/assume/facts.spock#limit_is_small", .holds⟩,
    ⟨⟨2, 1⟩, "doubles", .holds⟩]) acrossBound kernel_rfl%)

/-! ## A false one -/

theorem false_first : AssumeA subject "false_first" (.assumptionFalse 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "no", .fails⟩]) falseFirstBound kernel_rfl%

theorem false_third : AssumeA subject "false_third" (.assumptionFalse 2) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "also", .holds⟩, ⟨⟨3, 2⟩, "no", .fails⟩])
    falseThirdBound kernel_rfl%

/-- The claim lists every assumption, also the one after the false one. -/
theorem false_third_claim : Claim subject "false_third"
    [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "also"), (⟨3, 2⟩, "no"), (⟨3, 3⟩, "yes")] [] (.assumptionFalse 2) :=
  claim falseThirdBound kernel_rfl% false_third

/-- The first of two that fail is the one that counts. -/
theorem false_twice : AssumeA subject "false_twice" (.assumptionFalse 1) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "no", .fails⟩]) falseTwiceBound kernel_rfl%

theorem false_twice_not_second : ¬ AssumeA subject "false_twice" (.assumptionFalse 2) :=
  fun h => by cases assumeA_unique h false_twice

theorem across_false : AssumeA linked "across_false" (.assumptionFalse 2) :=
  assumeA (ev := [⟨⟨2, 0⟩, "controls/assume/facts.spock#limit_is_small", .holds⟩, ⟨⟨2, 1⟩, "doubles", .holds⟩,
    ⟨⟨2, 2⟩, "halves", .fails⟩]) acrossFalseBound kernel_rfl%

/-- The base model has `N = 4`, and this one has `N = 5`. -/
theorem derived_false : AssumeA subject "derived" (.assumptionFalse 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .fails⟩]) derivedBound kernel_rfl%

/-- The list of the base model is replaced, not extended. -/
theorem derived_list_claim : Claim subject "derived_list" [(⟨3, 0⟩, "no")] [] (.assumptionFalse 0) :=
  claim derivedListBound kernel_rfl% (assumeA (ev := [⟨⟨3, 0⟩, "no", .fails⟩]) derivedListBound kernel_rfl%)

/-! ## An undefined one -/

theorem fault_first : AssumeA subject "fault_first" (.assumptionFault 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "divides", .faults⟩]) faultFirstBound kernel_rfl%

theorem fault_second : AssumeA subject "fault_second" (.assumptionFault 1) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "divides", .faults⟩]) faultSecondBound kernel_rfl%

theorem fault_overflow : AssumeA subject "fault_overflow" (.assumptionFault 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "overflows", .faults⟩]) faultOverflowBound kernel_rfl%

theorem fault_choose : AssumeA subject "fault_choose" (.assumptionFault 2) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "yes", .holds⟩, ⟨⟨3, 2⟩, "chooses", .faults⟩])
    faultChooseBound kernel_rfl%

theorem fault_key : AssumeA subject "fault_key" (.assumptionFault 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "missing", .faults⟩]) faultKeyBound kernel_rfl%

/-- Undefined is not false. -/
theorem fault_not_false : ¬ AssumeA subject "fault_second" (.assumptionFalse 1) :=
  fun h => by cases assumeA_unique h fault_second

theorem fault_not_checked : ¬ AssumeA subject "fault_second" .assumptionsChecked :=
  fun h => by cases assumeA_unique h fault_second

/-! ## Evidence that is none -/

/-- A fault that is called false. -/
theorem no_fault_as_false : faultSecond.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "divides", .fails⟩]
    (.assumptionFalse 1) = false := kernel_rfl%

/-- The line says that it is undefined, and the outcome that it is false. -/
theorem no_mixed : faultSecond.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "divides", .faults⟩]
    (.assumptionFalse 1) = false := kernel_rfl%

/-- The lines in another order. -/
theorem no_reorder : falseThird.supports [⟨⟨3, 1⟩, "also", .holds⟩, ⟨⟨3, 0⟩, "yes", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩] (.assumptionFalse 2) = false := kernel_rfl%

/-- The names in another order at the right places. -/
theorem no_renamed : falseThird.supports [⟨⟨3, 0⟩, "also", .holds⟩, ⟨⟨3, 1⟩, "yes", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩] (.assumptionFalse 2) = false := kernel_rfl%

/-- The line of another entry of the same name. -/
theorem no_wrong_index : repeated.supports [⟨⟨3, 1⟩, "yes", .holds⟩, ⟨⟨3, 0⟩, "yes", .holds⟩,
    ⟨⟨3, 2⟩, "also", .holds⟩, ⟨⟨3, 3⟩, "yes", .holds⟩] .assumptionsChecked = false := kernel_rfl%

/-- Another setting than `assumptions`. -/
theorem no_wrong_position : single.supports [⟨⟨2, 0⟩, "yes", .holds⟩] .assumptionsChecked = false :=
  kernel_rfl%

/-- The right lines with another index of the failure. -/
theorem no_wrong_outcome : falseThird.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "also", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩] (.assumptionFalse 1) = false := kernel_rfl%

/-- The true one before the failure is left out. -/
theorem no_skipped : falseTwice.supports [⟨⟨3, 1⟩, "no", .fails⟩] (.assumptionFalse 1) = false := kernel_rfl%

/-- The first failure is called true, to reach the second. -/
theorem no_skipped_failure : falseTwice.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "no", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩] (.assumptionFalse 2) = false := kernel_rfl%

/-- The list stops before the one that fails. -/
theorem no_partial : falseThird.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "also", .holds⟩]
    .assumptionsChecked = false := kernel_rfl%

/-- A line too many, after the failure. -/
theorem no_extra : falseThird.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "also", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩, ⟨⟨3, 3⟩, "yes", .holds⟩] (.assumptionFalse 2) = false := kernel_rfl%

theorem no_empty : checked.supports [] .assumptionsChecked = false := kernel_rfl%

/-- A context without assumptions, which `readA` never gives, supports nothing. -/
theorem no_vacuous : ({ checked with assumptions := [] } : AssumeContext).supports [] .assumptionsChecked =
    false := kernel_rfl%

/-- A set past the limit is called true. -/
theorem no_past_limit : pastLimit.supports [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "many", .holds⟩,
    ⟨⟨3, 2⟩, "no", .fails⟩] (.assumptionFalse 2) = false := kernel_rfl%

/-! ## Quantifiers in pieces -/

/-- The values are 0 to 3, and `N` is 4. -/
abbrev Piece (xs : List V) : Prop :=
  Every quantified.prog (budget - 2) [] (body% "assume.json" "quantified" 0 []) xs

theorem every_low : Piece [.int 0, .int 1] := .of kernel_rfl%
theorem every_high : Piece [.int 2, .int 3] := .of kernel_rfl%

theorem every_domain : eval quantified.prog (budget - 2) [] (domain% "assume.json" "quantified" 0 []) =
    .ok (.list ([.int 0, .int 1] ++ [.int 2, .int 3])) := kernel_rfl%

theorem some_domain : eval quantified.prog (budget - 2) [] (domain% "assume.json" "quantified" 1 []) =
    .ok (.list ([.int 0, .int 1, .int 2] ++ .int 3 :: [])) := kernel_rfl%

theorem some_before : Never quantified.prog (budget - 2) [] (body% "assume.json" "quantified" 1 [])
    [.int 0, .int 1, .int 2] := .of kernel_rfl%

theorem runs_every : eval quantified.prog budget [] (.call (pred% "assume.json" "quantified" 0) []) =
    .ok (.bool true) := (eval_nullary rfl).trans (eval_all every_domain (every_low.append every_high))

theorem runs_some : eval quantified.prog budget [] (.call (pred% "assume.json" "quantified" 1) []) =
    .ok (.bool true) := (eval_nullary rfl).trans (eval_exists some_domain some_before kernel_rfl%)

theorem quantified_checked : AssumeA subject "quantified" .assumptionsChecked :=
  checkedA quantifiedBound rfl ((AssumeContext.Before.none.next (AssumeContext.at_of rfl runs_every rfl)).next
    (AssumeContext.at_of rfl runs_some rfl))

/-- No piece has a value at which the body is false. -/
theorem no_false_piece : ¬ Piece [.int 2, .int 3, .int 4] := by
  have false_there : quant true (fun v => eval quantified.prog (budget - 2) (v :: [])
      (body% "assume.json" "quantified" 0 [])) [.int 2, .int 3, .int 4] = .ok (.bool false) := kernel_rfl%
  intro h
  cases false_there.symm.trans h

/-- The first piece alone is not the domain. -/
theorem no_missing_piece : eval quantified.prog (budget - 2) [] (domain% "assume.json" "quantified" 0 []) ≠
    .ok (.list [.int 0, .int 1]) := by
  intro h
  cases every_domain.symm.trans h

/-- The pieces in the other order are not the domain. -/
theorem no_swapped_pieces : eval quantified.prog (budget - 2) [] (domain% "assume.json" "quantified" 0 []) ≠
    .ok (.list ([.int 2, .int 3] ++ [.int 0, .int 1])) := by
  intro h
  cases every_domain.symm.trans h

/-! ## No result -/

/-- The third is false, and the second, which has no value here, comes before it. -/
theorem past_limit_silent : SilentA subject "past_limit" :=
  silent_of_blocked (i := 1) (why := "set budget") pastLimitBound kernel_rfl%

/-- The evaluator once had no result past 4,096 elements. It lists the subsets of 13 numbers, and the third is false. -/
theorem past_budget_false : AssumeA subject "past_budget" (.assumptionFalse 2) :=
  assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "wide", .holds⟩, ⟨⟨3, 2⟩, "no", .fails⟩]) pastBudgetBound kernel_rfl%

theorem past_range_checked : AssumeA subject "past_range" .assumptionsChecked :=
  assumeA (ev := [⟨⟨3, 0⟩, "long", .holds⟩]) pastRangeBound kernel_rfl%

/-- The source means the same by that range. -/
theorem past_range_meant : AssumeU subject "past_range" .assumptionsChecked :=
  checkedU pastRangeBound rfl (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl))

/-- Only ranges and `maps` have no limit there. The subsets of 55 numbers are a gap still, and there is no claim. -/
theorem past_limit_unmeant : SilentU subject "past_limit" :=
  silentU_of (i := 1) (why := .frame "set budget") pastLimitBound (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl)) rfl kernel_rfl%

theorem past_limit_no_claim {as xs out} : ¬ Claim subject "past_limit" as xs out :=
  fun h => past_limit_unmeant out (claim_iff.mpr ⟨as, xs, h⟩)

/-- What comes after a failure is not evaluated, as in the engine. -/
theorem before_limit : AssumeA subject "false_before_limit" (.assumptionFalse 0) :=
  assumeA (ev := [⟨⟨3, 0⟩, "no", .fails⟩]) beforeLimitBound kernel_rfl%

/-! ## What a claim must say -/

/-- An expectation is no part of a result, and the claim must say that it is there. -/
theorem expects_ok_claim : Claim subject "expects_ok" [(⟨3, 0⟩, "yes")] [("expect", 4)] .assumptionsChecked :=
  claim expectsOkBound kernel_rfl% (assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩]) expectsOkBound kernel_rfl%)

theorem expect_hidden {out} : ¬ Claim subject "expects_ok" [(⟨3, 0⟩, "yes")] [] out :=
  fun h => absurd (claim_fixed h expects_ok_claim).2.1 (by decide)

/-- The suite expects the failure. It is a failure all the same. -/
theorem expects_false_claim : Claim subject "expects_false" [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "no")] [("expect", 4)]
    (.assumptionFalse 1) :=
  claim expectsFalseBound kernel_rfl%
    (assumeA (ev := [⟨⟨3, 0⟩, "yes", .holds⟩, ⟨⟨3, 1⟩, "no", .fails⟩]) expectsFalseBound kernel_rfl%)

theorem claim_reordered {out} : ¬ Claim subject "false_third"
    [(⟨3, 1⟩, "also"), (⟨3, 0⟩, "yes"), (⟨3, 2⟩, "no"), (⟨3, 3⟩, "yes")] [] out :=
  fun h => absurd (claim_fixed h false_third_claim).1 (by decide)

theorem claim_short {out} : ¬ Claim subject "false_third" [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "also"), (⟨3, 2⟩, "no")] []
    out := fun h => absurd (claim_fixed h false_third_claim).1 (by decide)

theorem claim_extra {out} : ¬ Claim subject "checked" [(⟨3, 0⟩, "yes"), (⟨3, 1⟩, "also"), (⟨3, 2⟩, "low"),
    (⟨3, 3⟩, "guarded"), (⟨3, 4⟩, "colors"), (⟨3, 5⟩, "longest")] [("deadlock", 4)] out :=
  fun h => absurd (claim_fixed h checked_claim).2.1 (by decide)

/-! ## Models with states -/

/-- A model with states has assumptions as well, and no claim here. -/
theorem with_states_silent : SilentA subject "with_states" :=
  silent_of_refusedA (why := "no states for init") kernel_rfl%

/-- It does have a reading with states. So the two readers part the models, and neither covers for the other. -/
theorem with_states_reads : (readC subject "with_states").toOption.isSome = true := kernel_rfl%

/-- The model with only assumptions has no claim about states, whatever a claim could say. -/
theorem checked_no_states :
    (∀ scope ks pending o, ¬ SourceStatementV11.Claim subject "checked" scope ks pending o) ∧
    (∀ scope ks ps pending o, ¬ StepStatementV11.Claim subject "checked" scope ks ps pending o) ∧
    ∀ route scope ks ps rs pending o,
      ¬ RefineStatementV11.Claim subject "checked" route scope ks ps rs pending o :=
  claim_no_states checked_claim

theorem no_model : SilentA subject "nothing" := silent_of_unreadA kernel_rfl%

end F0.V11.AssumeControls

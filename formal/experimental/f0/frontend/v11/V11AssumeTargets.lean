import V11AssumeQuote
import V11AssumeCert
import CanonicalQuote
import AssumeStatementV11

/-!
# Assumptions of the corpus

- `car_talk_puzzle.spock::model_1` has one assumption and `simple_math.spock::seven_values` has eight. All are
  true.
- `car_talk_puzzle.spock::model_2` and `sums_even.spock::mc` have a set that is larger than `budgetSet`, so the
  evaluator has no result for them (`carWide_silent`, `sums_silent`).
- `sums_claim` has the result of `sums_even.spock::mc` all the same, by the rule for ranges. `even(x + x)` is evaluated
  once for all the numbers from 0 to 1000000, and the range is not listed.

`V11AssumeWide` has the other three models, and `car_talk_puzzle.spock::model_2` by the rule for tables. `controls/assume/run.py` compiles this beside the exported graphs.
-/

namespace F0.V11.AssumeTargets
open AssumeStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def car : Surface.Graph := inputGraph% "car_talk_puzzle.json"
def math : Surface.Graph := inputGraph% "simple_math.json"
def sums : Surface.Graph := inputGraph% "sums_even.json"

def carContext : AssumeContext := assume% "car_talk_puzzle.json" "model_1"
def carWideContext : AssumeContext := assume% "car_talk_puzzle.json" "model_2"
def mathContext : AssumeContext := assume% "simple_math.json" "seven_values"
def sumsContext : AssumeContext := assume% "sums_even.json" "mc"

theorem carBound : readA car "model_1" = .ok carContext := kernel_rfl%
theorem carWideBound : readA car "model_2" = .ok carWideContext := kernel_rfl%
theorem mathBound : readA math "seven_values" = .ok mathContext := kernel_rfl%
theorem sumsBound : readA sums "mc" = .ok sumsContext := kernel_rfl%

/-! ## Checked -/

theorem car_checked : AssumeA car "model_1" .assumptionsChecked :=
  assumeA (ev := [⟨⟨2, 0⟩, "model_1_prints", .holds⟩]) carBound kernel_rfl%

theorem car_claim : Claim car "model_1" [(⟨2, 0⟩, "model_1_prints")] [] .assumptionsChecked :=
  claim carBound kernel_rfl% car_checked

theorem math_checked : AssumeA math "seven_values" .assumptionsChecked :=
  assumeA (ev := [⟨⟨8, 0⟩, "implication_is_a_disjunction", .holds⟩,
    ⟨⟨8, 1⟩, "a_disjunction_is_no_conjunction", .holds⟩, ⟨⟨8, 2⟩, "sets_ignore_repeats_and_order", .holds⟩,
    ⟨⟨8, 3⟩, "union_and_intersection", .holds⟩, ⟨⟨8, 4⟩, "subset", .holds⟩, ⟨⟨8, 5⟩, "difference", .holds⟩,
    ⟨⟨8, 6⟩, "membership", .holds⟩, ⟨⟨8, 7⟩, "subset_is_intersection", .holds⟩]) mathBound kernel_rfl%

theorem math_claim : Claim math "seven_values"
    [(⟨8, 0⟩, "implication_is_a_disjunction"), (⟨8, 1⟩, "a_disjunction_is_no_conjunction"),
      (⟨8, 2⟩, "sets_ignore_repeats_and_order"), (⟨8, 3⟩, "union_and_intersection"), (⟨8, 4⟩, "subset"),
      (⟨8, 5⟩, "difference"), (⟨8, 6⟩, "membership"), (⟨8, 7⟩, "subset_is_intersection")] []
    .assumptionsChecked := claim mathBound kernel_rfl% math_checked

/-! ## Past the budget: the evaluator has no result -/

/-- `maps` of four keys and fifteen values asks for 15^4 = 50625 maps, and the budget is 4096. -/
theorem carWide_blocked : carWideContext.blocked 0 "set budget" = true := kernel_rfl%

theorem carWide_silent : SilentA car "model_2" := silent_of_blocked carWideBound carWide_blocked

/-- The first assumption is true, and the domain of the second has 1000001 numbers. -/
theorem sums_blocked : sumsContext.blocked 1 "set budget" = true := kernel_rfl%

theorem sums_silent : SilentA sums "mc" := silent_of_blocked sumsBound sums_blocked

theorem sums_first : sumsContext.At 0 .holds := AssumeContext.at_of rfl (r := .ok (.bool true)) kernel_rfl% rfl

/-! ## Past the budget: the rule for ranges -/

/-- `all x in 0..=1_000_000 { even(x + x) }`. The sum is `2 * x + 0`, from 0 to 2000000, so it does not overflow, and its
remainder by 2 is 0 for every `x`. -/
theorem sums_t1 : evalU sumsContext.prog budget [] (.call (pred% "sums_even.json" "mc" 1) []) = .ok (.bool true) :=
  (evalU_nullary rfl).trans (all_range rfl rfl kernel_rfl%)

theorem sums_checked : AssumeU sums "mc" .assumptionsChecked :=
  checkedU sumsBound rfl ((AssumeContext.BeforeU.none.next sums_first.meant).next (AssumeContext.atU_of rfl sums_t1 rfl))

theorem sums_claim : Claim sums "mc" [(⟨1, 0⟩, "max_nat_is_natural"), (⟨1, 1⟩, "t1")] [] .assumptionsChecked :=
  claimU sumsBound kernel_rfl% sums_checked

/-- It is a claim about assumptions and none about states. -/
theorem sums_no_states :
    (∀ scope ks pending o, ¬ SourceStatementV11.Claim sums "mc" scope ks pending o) ∧
    (∀ scope ks ps pending o, ¬ StepStatementV11.Claim sums "mc" scope ks ps pending o) ∧
    ∀ route scope ks ps rs pending o, ¬ RefineStatementV11.Claim sums "mc" route scope ks ps rs pending o :=
  claim_no_states sums_claim

end F0.V11.AssumeTargets

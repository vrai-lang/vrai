import V11AssumeQuote
import V11AssumeCert
import CanonicalQuote
import AssumeStatementV11

/-!
# Assumptions of the corpus

- `car_talk_puzzle.spock::model_1` has one assumption and `simple_math.spock::seven_values` has eight. All are
  true.
- `car_talk_puzzle.spock::model_2` and `sums_even.spock::mc` have no result: a set in an assumption is larger than
  `budgetSet`. The engine finds both true, and that is no evidence here.

`V11AssumeWide` has the other three models. `controls/assume/run.py` compiles this beside the exported graphs.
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

/-! ## Past the budget -/

/-- `maps` of four keys and fifteen values asks for 15^4 = 50625 maps, and the budget is 4096. -/
theorem carWide_blocked : carWideContext.blocked 0 "set budget" = true := kernel_rfl%

theorem carWide_silent : SilentA car "model_2" := silent_of_blocked carWideBound carWide_blocked

/-- The first assumption is true, and the domain of the second has 1000001 numbers. -/
theorem sums_blocked : sumsContext.blocked 1 "set budget" = true := kernel_rfl%

theorem sums_silent : SilentA sums "mc" := silent_of_blocked sumsBound sums_blocked

theorem sums_first : sumsContext.At 0 .holds := AssumeContext.at_of rfl (r := .ok (.bool true)) kernel_rfl% rfl

end F0.V11.AssumeTargets

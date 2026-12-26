import RunsSolution
import RunsAgree
import RunsReaches
import RunsLemma0
import RunsLemma1
import RunsLemma2
import RunsModel2
import AssumeStatementV11

/-!
# The corpus models whose assumptions are proved in pieces

- `stones.spock::forty_pounds`: of the 478 partitions of 40, the first 42 do not weigh every weight, and the
  next one does.
- `transitive_closure.spock::up_to_three`: both assumptions hold of all 512 relations over three numbers.
- `reachability_test.spock::all_graphs`: the lemmas hold of all 512 graphs of three nodes.
- `car_talk_puzzle.spock::model_2`: `breaks` keeps 27 of 50625 tables, and 11 of the 27 are solutions. The
  result is by the rule for tables, which does not build the set of them.

`controls/assume/wide.py` writes and compiles the `Runs` modules. Each proves what one assumption comes to, from
pieces that together are all the values of its quantifier.
-/

namespace F0.V11.AssumeWide
open AssumeStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

theorem stones_checked : AssumeA stones "forty_pounds" .assumptionsChecked :=
  checkedA stonesBound rfl ((AssumeContext.Before.none.next
    (AssumeContext.at_of rfl (r := .ok (.bool true)) kernel_rfl% rfl)).next (AssumeContext.at_of rfl runs_solution rfl))

theorem stones_claim : Claim stones "forty_pounds"
    [(⟨2, 0⟩, "sizes_are_sane"), (⟨2, 1⟩, "a_solution_exists")] [] .assumptionsChecked :=
  claim stonesBound kernel_rfl% stones_checked

theorem closure_checked : AssumeA closure "up_to_three" .assumptionsChecked :=
  checkedA closureBound rfl ((AssumeContext.Before.none.next (AssumeContext.at_of rfl runs_agree rfl)).next
    (AssumeContext.at_of rfl runs_reaches rfl))

theorem closure_claim : Claim closure "up_to_three"
    [(⟨0, 0⟩, "tc1_to_tc4_agree"), (⟨0, 1⟩, "tc5_agrees")] [] .assumptionsChecked :=
  claim closureBound kernel_rfl% closure_checked

theorem reachability_checked : AssumeA reachability "all_graphs" .assumptionsChecked :=
  checkedA reachabilityBound rfl ((((AssumeContext.Before.none.next (AssumeContext.at_of rfl runs_lemma_0 rfl)).next
    (AssumeContext.at_of rfl runs_lemma_1 rfl)).next (AssumeContext.at_of rfl runs_lemma_2 rfl)).next
    (AssumeContext.at_of rfl (r := .ok (.bool true)) kernel_rfl% rfl))

theorem reachability_claim : Claim reachability "all_graphs"
    [(⟨1, 0⟩, "lemma_0"), (⟨1, 1⟩, "lemma_1"), (⟨1, 2⟩, "lemma_2"), (⟨1, 3⟩, "lemma_3")] []
    .assumptionsChecked := claim reachabilityBound kernel_rfl% reachability_checked

/-! ## Past the budget -/

theorem car_checked : AssumeU car "model_2" .assumptionsChecked :=
  checkedU carBound rfl (AssumeContext.BeforeU.none.next (AssumeContext.atU_of rfl runs_model_2 rfl))

theorem car_claim : Claim car "model_2" [(⟨2, 0⟩, "model_2_prints")] [] .assumptionsChecked :=
  claimU carBound kernel_rfl% car_checked

/-- It is a claim about assumptions and none about states. -/
theorem car_no_states :
    (∀ scope ks pending o, ¬ SourceStatementV11.Claim car "model_2" scope ks pending o) ∧
    (∀ scope ks ps pending o, ¬ StepStatementV11.Claim car "model_2" scope ks ps pending o) ∧
    ∀ route scope ks ps rs pending o, ¬ RefineStatementV11.Claim car "model_2" route scope ks ps rs pending o :=
  claim_no_states car_claim

/-- The filter keeps no other list than the 27 partitions. -/
theorem breaks_exact {xs} (h : xs ≠ partitions) : evalU carContext.prog (budget - 7) [] (.call 2 []) ≠ .ok (.list xs) :=
  fun k => by
    cases runs_breaks.symm.trans k
    exact h rfl

/-- The comparison of `model_2_prints` is false with any other list than the 11 sequences. -/
theorem printed_exact {xs} (h : xs ≠ sequences) :
    evalU carContext.prog (budget - 1) [] (.op .eq [operand% "car_talk_puzzle.json" "model_2" 9 0, .lit (.list xs)]) =
      .ok (.bool false) := by
  refine (evalU_op2 (n := budget - 2) printed rfl).trans ?_
  change SourceSem.Res.ok (V.bool ((V.list sequences).same (.list xs))) = _
  cases e : (V.list sequences).same (.list xs)
  · rfl
  · exact absurd (V.list.inj (same_iff.mp e)).symm h

/-- So the list without its eighth sequence, 1, 2, 6 and 6, makes the assumption false. -/
theorem dropped_solution :
    evalU carContext.prog (budget - 1) [] (.op .eq [operand% "car_talk_puzzle.json" "model_2" 9 0,
      .lit (.list (sequences.eraseIdx 7))]) = .ok (.bool false) :=
  printed_exact fun h => absurd (congrArg List.length h) (by decide)

end F0.V11.AssumeWide

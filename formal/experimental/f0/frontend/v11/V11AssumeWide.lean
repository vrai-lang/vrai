import RunsSolution
import RunsAgree
import RunsReaches
import RunsLemma0
import RunsLemma1
import RunsLemma2
import AssumeStatementV11

/-!
# The corpus models whose assumptions are proved in pieces

- `stones.spock::forty_pounds`: of the 478 partitions of 40, the first 42 do not weigh every weight, and the
  next one does.
- `transitive_closure.spock::up_to_three`: both assumptions hold of all 512 relations over three numbers.
- `reachability_test.spock::all_graphs`: the lemmas hold of all 512 graphs of three nodes.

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

end F0.V11.AssumeWide

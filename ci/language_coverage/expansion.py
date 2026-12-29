"""Live matrix registrations. Expected answers never go to either checker."""
from dataclasses import dataclass
from hashlib import sha256

from cases import CASES, HERE
from inventory import require
import measured
from measured import PAIRS, fixture

# Keep the exact expansion.py from the frozen run. New runs fingerprint this
# module, including this pin on the registrations they inherit.
require(sha256((HERE / "measured.py").read_bytes()).hexdigest() ==
        "9853955b46c5bff72e9d33ed739426c62a2d9afec348b0dc65ec015c828eefbe", "stale measured registrations")
BASELINE = CASES | measured.additions()


@dataclass(frozen=True)
class Exercise:
    file: str
    model: str
    duty: str
    witness: str


def branch(model: str, witness: str) -> Exercise:
    return Exercise("last/paths", model, "State::" + model, witness)


def probability(model: str, witness: str) -> Exercise:
    return Exercise("last/chances", model, "State::" + model, witness)


CANDIDATES = {
    "BranchFormula.And": branch("both", "The detour reaches both 2 and 1. The toggle reaches only 1."),
    "BranchFormula.Implies": branch("implies_goal", "At 0 the premise holds. The first change must reach 1, but the detour goes to 2 first."),
    "BranchFormula.Not": branch("avoids", "The toggle excludes 2. The jump reaches the forbidden state."),
    "BranchFormula.Or": branch("either", "The toggle satisfies the left disjunct. The jump satisfies neither at 0."),
    "BranchFormula.State": branch("at_goal", "Only the toggle reaches a state where adding one gives two."),
    "BranchOp.Always": branch("stays_small", "The toggle stays below 2. The jump breaks the bound on the first change."),
    "BranchOp.Inevitably": branch("must_visit", "Changing from 0 forces a visit to 1 on the toggle. The jump cycle avoids 1."),
    "BranchOp.Possibly": branch("can_visit", "The toggle can visit 1. Only 0 and 2 are reachable by jumping."),
    "BranchOp.PossiblyFair": Exercise("last/continuation", "extendible", "State::extendible",
        "Both reach 1. Advancing can take the fair exit to 2 repeatedly. Parking leaves it enabled forever."),
    "BranchOp.PossiblyNext": branch("immediate", "Both paths reach 1. Only the toggle reaches it on the next change."),
    "BranchOp.PotentiallyAlways": branch("safe_cycle", "The toggle permits a forever-small cycle. Every changing path of the jump visits 2."),
    "bounded.binary": branch("both_soon", "The split permits a change to each goal. The detour reaches 2 in one change but 1 only in two."),
    "bounded.possibly": branch("before_limit", "The toggle reaches 1 at the one-change deadline. The detour arrives one change late."),
    "bounded.possibly_fair": Exercise("last/continuation", "prompt", "State::prompt",
        "Both reach 1 in one change. Only advancing allows a fair continuation from that hit."),
    "ProbabilityOp.AlmostSurely": probability("certain", "Repeated draws hit 1 almost surely. A single draw can strand the process at 2."),
    "ProbabilityOp.PositivelyAll": probability("every_choice", "One draw gives every scheduler a chance at 1. An optional draw lets a scheduler wait forever."),
    "ProbabilityOp.PositivelyExists": probability("some_choice", "A scheduler can choose the optional draw. Drawing only 0 or 2 cannot hit 1."),
    "steps_to": branch("follows_toggle", "Each toggle edge belongs to the action. Jumping from 0 to 2 fails membership."),
    "Temporal.Step": Exercise("last/two_state", "unit_steps", "State::unit_steps",
        "Every changing toggle step satisfies the equation. The jump from 0 to 2 violates it."),
    "setting.step_properties": Exercise("last/duties", "unit", "State::unit",
        "Both toggle edges satisfy the step equation. At 0 the jump returns 2 instead of 1."),
    "setting.properties": Exercise("last/duties", "monitored", "State::safe",
        "The toggle stays below 2. The jump visits 2 and violates the monitored property."),
    "setting.inductive": Exercise("last/duties", "induction", "State::small",
        "The sole inductive declaration requires n below 2. The jump breaks it from the initial state."),
    "setting.hidden": Exercise("last/trace", "hidden", "State::small",
        "The named hidden send is enabled at 0. It reaches 1 or breaks small at 2. This checks its inclusion, not trace replay."),
    "setting.constraints": Exercise("last/cuts", "state_cut", "State::small",
        "Cutting at 1 checks that successor and stops. Admitting 1 reaches 2 and violates small."),
    "setting.step_constraints": Exercise("last/cuts", "step_cut", "State::small",
        "Requiring a decrease cuts the first edge. Admitting successors allows both edges to 2."),
    "model.assumptions_only": Exercise("last/assumptions", "alone", "positive",
        "Before any state exists the sole assumption requires positive N. Change 1 to 0."),
    "handler.binding": Exercise("last/handler", "binding", "State::small",
        "The same call on the stored receiver returns 1 under Cell and 2 under Double."),
    "TypeExprKind.AnyTrait": Exercise("last/handler", "receiver", "State::small",
        "The Cell stored as any Counter advances by 1 or 2. The larger argument breaks the bound."),
    "TypeExprKind.Fn": Exercise("last/callback", "callback", "State::bounded",
        "The supplied function tests the reachable number. Only the jump gives it 2."),
    "TypeDef.Atoms": Exercise("last/atoms", "seats", "State::fits",
        "Adding the only seat twice cannot break the bound. With two distinct seats, adding both breaks it."),
    "fairness.strong": Exercise("last/schedule", "strong", "State::visits",
        "Enter is enabled only at 0 on the bypass cycle. Strong fairness excludes that cycle, weak fairness admits it."),
    "fairness.changes": Exercise("last/schedule", "changes", "State::visits",
        "On the bypass cycle the view of n equal to 1 stays false. The view of n equal to 0 changes on both edges."),
    "setting.fairness": Exercise("last/schedule", "scheduled", "State::reaches_two",
        "Weak fairness forces departure from 0. Without the list a stuttering run misses 2."),
    "fairness.bound": Exercise("first/bound", "bound", "State::visit",
        "The instance for 2 forces the visit. Keeping only the instance for 1 permits waiting at 1."),
    "refinement.fair": Exercise("first/fair_ref", "fair_ref", "refines target::goal via State::view: fairness",
        "Removing fairness of finish admits an infinite wait while the abstract finish remains enabled."),
    "ModelEntry.Refines": Exercise("middle/refinement", "follows", "refines unit via State::image",
        "The identity map preserves each toggle edge. The jump to 2 is absent from the target."),
    "ExprKind.Int": Exercise("first/integer_literal", "integer_literal", "State::safe",
        "The toggle reaches 16. The jump reaches the excluded endpoint of the strict bound 17."),
    "ExprKind.Atom": Exercise("first/atom", "atom", "State::safe",
        "START, OTHER and BLOCKED bind distinct Node atoms. Only the jump reaches BLOCKED."),
    "ModelEntry.Atoms": Exercise("middle/atoms", "single_node", "State::single_node",
        "The action counts the nodes bound by the model. A second distinct atom breaks the bound."),
    "ModelEntry.Type": Exercise("middle/binding", "within_limit", "State::within_limit",
        "The model binds Limit to One or Two. The borrowed receiver returns the value stored by that handler."),
    "Item.Interface": Exercise("first/interface", "interface", "State::safe",
        "The effect lowers to an interface. Calling increment with 1 returns 2 and calling it with 2 returns 3."),
    "TraitKeyword.Effect": Exercise("first/operation", "operation", "State::safe",
        "The handler stores the input. Doubling the previous input on the second call returns 2 or 4."),
    "TraitKeyword.Trait": Exercise("first/trait_call", "trait_call", "State::safe",
        "The Int implementation lifts the reached value by one. Only the jump gives 3."),
    "generic-impl": Exercise("first/generic_method", "generic_method", "State::safe",
        "Reading the stored Int through Box.get yields 2 only on the jump."),
    "generic-struct": Exercise("first/generic_record", "generic_record", "State::safe",
        "The second field of Pair<Bool, Int> reaches the excluded endpoint 2 on the jump."),
    "generic-variant": Exercise("first/generic_sum", "generic_sum", "State::safe",
        "Matching Sample in Reading<Int> exposes the jumped value 2, outside the bound of 1."),
    "function-parameter": Exercise("first/parameter", "parameter", "State::safe",
        "Applying the supplied increment to the jumped value returns 3, beyond the bound of 2."),
    "method.seq.all": Exercise("middle/seq_all", "all_small", "State::all_small",
        "The second element of [1, n] violates the universal bound exactly when n reaches 2."),
    "method.seq.any": Exercise("middle/seq_any", "any_small", "State::any_small",
        "Only the second element of [3, n] can witness the bound, and jumping to 2 removes it."),
    "method.seq.fold": Exercise("middle/seq_fold", "decimal_digits", "State::decimal_digits",
        "The left fold reads [1, n] as decimal digits. The jump gives 12, outside the strict bound."),
    "method.seq.map": Exercise("middle/seq_map", "increment_each", "State::increment_each",
        "The second increment agrees with the reduced value on 0 and 1. At 2 it gives 3 instead of 1."),
    "branch.deadline": Exercise("first/branch", "branch", "State::soon",
        "Both paths reach 2. The detour through 1 misses the one-change deadline."),
    "constrained.property": Exercise("first/admitted", "admitted", "State::safe",
        "Excluding 2 forces recurring visits to 0. Admitting 2 allows staying there forever."),
    "refinement.constraint": Exercise("first/limited_ref", "limited_ref", "refines limit::goal via State::project",
        "The abstract system accepts the step from 0 to 1. Admitting 1 exposes the unmatched step from 1 to 2."),
    "effect-handler": Exercise("first/handler", "handler", "State::safe",
        "The action reads the stored Cell through its handler. Switching from One to Two returns 2."),
    "function-constant": Exercise("first/function_const", "function_const", "State::safe",
        "The model supplies the function that accepts 0 and 1 and rejects 2."),
    "local-function": Exercise("first/local_fn", "local_fn", "State::safe",
        "The local function captures the current number. Adding 1 reaches 3 only after the jump."),
    "pure-trait-law": Exercise("first/law", "law", "Laws::Join_idem_Bool",
        "The generated law checks idempotence. Flipping the result breaks the law on the initial input false."),
    "setting.symmetry": Exercise("last/atoms", "orbit", "State::fits",
        "Replacing the occupied seat preserves a singleton. Accumulating a different seat breaks the bound even under renaming."),
}
require(BASELINE.keys().isdisjoint(CANDIDATES), "already registered")


def additions():
    pairs = measured.additions()
    for key, e in CANDIDATES.items():
        # The written law models check a constant assumption. Only the
        # generated models ask for the trait law itself.
        tail = "_laws" if key == "pure-trait-law" else ""
        pairs[key] = tuple((fixture(e.file), e.model + suffix + tail) for suffix in ("_ok", "_bad"))
    return pairs


def files(entry):
    if entry == fixture("first/fair_ref"):
        return [entry, fixture("first/target")]
    if entry == fixture("first/limited_ref"):
        return [entry, fixture("first/limit")]
    return measured.files(entry)


# Bind the reachability arguments to the reviewed fixture bytes, including imports.
SOURCES = {
    "ci/language_pairs/first/admitted.spock": "201df642690860b555969bbd685d3caa7b4aaea9a49d9257c87a2d9c69134d91",
    "ci/language_pairs/first/atom.spock": "ab3ada259b3530995ffc2481e4e7f0e76562914d12ae9c4b89b7cf38914e14de",
    "ci/language_pairs/first/bound.spock": "aabb30dc986ab250ce97c254d6ce76b79874e2b42ab6fa620c052a538a0e6656",
    "ci/language_pairs/first/branch.spock": "81faf982687ae60c2268c922eb1d9824257d8c2316bd6b953c264391c76ea732",
    "ci/language_pairs/first/fair_ref.spock": "c72a1e2e4bf7d864039c2ceb0e4883e78c71a95c62858173affaea04eafdda22",
    "ci/language_pairs/first/function_const.spock": "bab5ae756dfa6754f34f696f7de4e13b58b3207f8f70dfdf09a7d6c9b9e3b489",
    "ci/language_pairs/first/generic_method.spock": "2680ec773f43795f195995df2affd47a8acd59e25ae8907b562b5e665da19b76",
    "ci/language_pairs/first/generic_record.spock": "04a8015639cee123a379dedeeb52bc6b79e2dd49dc517d56edb708cc7c39d660",
    "ci/language_pairs/first/generic_sum.spock": "e305cd8bc0877ea61f8b54d49ebd9995a7329879ea7721952cc0a4c3a601271e",
    "ci/language_pairs/first/handler.spock": "f4bc9e64f115f42cea1a92b150fbda5d01161f4908e97c5a4bd14fc69d3c871f",
    "ci/language_pairs/first/integer_literal.spock": "282814c70132b13e765f8414206f92a76d88ce89e5c0557d2a6a81541939a803",
    "ci/language_pairs/first/interface.spock": "8d6055ceb42a675e47fc11b7a9d6fb33b344154c9e6bcbeb49fef76b33d648db",
    "ci/language_pairs/first/law.spock": "61d83b394a0b26147e39d1166154ad8bbf03a63c439c0f711511618d6b9a6b65",
    "ci/language_pairs/first/limit.spock": "570941b82af56bc199fc56626dc4e9ce8237a116ef0e6e409fef093673ac90e8",
    "ci/language_pairs/first/limited_ref.spock": "d30512547dec7a27f308adda89db1dfc6f5bbc5d729376e1695a6cbc7d908225",
    "ci/language_pairs/first/local_fn.spock": "a008938a616014f81933f9217ea936957763c307f974c67bd6c5e1578d9e98c9",
    "ci/language_pairs/first/operation.spock": "70955ec7d22a3aa7abeed8ed0fc552b3515d2755276e61d45a389d661f3ebdfa",
    "ci/language_pairs/first/parameter.spock": "4be5b321c668c436f1cac0aefc85452b39ad95878cc3a2dad0af6a160a604c29",
    "ci/language_pairs/first/target.spock": "3c9f9464b990e22da043ca5fa192a64656920bf4bd8a4c5df825d84dbe53223f",
    "ci/language_pairs/first/trait_call.spock": "6bc5997e0960a5923724211219e32e6a7dd3299b52c74787a52d32ed241dc7ad",
    "ci/language_pairs/last/assumptions.spock": "b2defe0433241f059bf3485cb2c783e55e8ff606488627544c297b851941c1c0",
    "ci/language_pairs/last/atoms.spock": "4b6518eac4e117ae96ed2e69b29f0e22369caaa346fdcb456b742c1389ed6d2f",
    "ci/language_pairs/last/callback.spock": "9047092a58e791597e1e982e04b3d9976de90ca67d3be2a1582de5f08567d67f",
    "ci/language_pairs/last/chances.spock": "9532083777e1fcfe0e041785eefa6f48c9e42c80df8ec2132666e41eb92ed61c",
    "ci/language_pairs/last/continuation.spock": "53912398499a402e2b0bd450b2243317476620b8c66755150dcbd44a65d9853c",
    "ci/language_pairs/last/cuts.spock": "6052727e4cb2424d0126c843effac9fa298928ef8fa634fc237c52013ca26b40",
    "ci/language_pairs/last/duties.spock": "1db01588d7abda6fa56e60b6cd2a8a785e8b4f52894a95e4562a77dc982c5406",
    "ci/language_pairs/last/handler.spock": "3db114eb00acc81571bf31f4ee2cfcc4433f5807c1119ad4bf1c3ab02887041d",
    "ci/language_pairs/last/paths.spock": "ece02acc5c28c5168a51bde3f273c18713bd535f4576855e0520d0254a2e5b13",
    "ci/language_pairs/last/schedule.spock": "fdd7579ae806cbd72badedeb91206faa9b05be70637853912a907bb29abceac7",
    "ci/language_pairs/last/two_state.spock": "7a2c919e3c7c75f3ce2ba13cae4a07d0bca2bc51ab0a3fb5dcd6e3400ef25921",
    "ci/language_pairs/last/trace.spock": "c784251633453a3f1034482f40925653d360978886e2ecbd43d4f3647aba9213",
    "ci/language_pairs/middle/atoms.spock": "6fedfe768a9c7d7bb190365f77774cf8c4e4b5b75463fed0789fc80d409cbcd8",
    "ci/language_pairs/middle/binding.spock": "61856a849d8e0c0173c3ada1024d9ac4d49d18af84bdcd68178e61ef8a5406a6",
    "ci/language_pairs/middle/refinement.spock": "56df32009db181a708d7042c0a5a3dd97871e3ed993df1be98c019ef75e706ad",
    "ci/language_pairs/middle/seq_all.spock": "92ca65a3fae31c18014085a6baf43d55836961fe8533576dcc0f1134923a6fcb",
    "ci/language_pairs/middle/seq_any.spock": "5bea732bdef118a3919a55553947dd7ad8ada5da9354de7e9d723ba6bc360bf7",
    "ci/language_pairs/middle/seq_fold.spock": "f258436231dbc33f232ba641f26f11ff58fa3b75f5d4dd001248acfc474ef89d",
    "ci/language_pairs/middle/seq_map.spock": "29679971ed5c95b9f3e726a8d5839ee36f325f18305c39700d462e6c4e761552",
}

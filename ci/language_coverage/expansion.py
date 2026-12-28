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
    "method.seq.all": Exercise("sequence_functions", "small_entries", "State::small_entries",
        "Every entry is small at 0 and 1. At 2 the second entry breaks the bound."),
    "method.seq.any": Exercise("sequence_functions", "has_small", "State::has_small",
        "Only the second entry can witness the bound. At 2 neither entry does."),
    "method.seq.map": Exercise("sequence_functions", "increment_entries", "State::increment_entries",
        "The second increment gives 1 or 2 on the toggle and 3 on the jump."),
    "BranchFormula.And": branch("both", "The detour reaches both 2 and 1. The toggle reaches only 1."),
    "BranchFormula.Implies": branch("implies_goal", "At 0 the premise holds. The first change must reach 1, but the detour goes to 2 first."),
    "BranchFormula.Not": branch("avoids", "The toggle excludes 2. The jump reaches the forbidden state."),
    "BranchFormula.Or": branch("either", "The toggle satisfies the left disjunct. The jump satisfies neither at 0."),
    "BranchFormula.State": branch("at_goal", "Only the toggle reaches a state where adding one gives two."),
    "BranchOp.Always": branch("stays_small", "The toggle stays below 2. The jump breaks the bound on the first change."),
    "BranchOp.Inevitably": branch("must_visit", "Changing from 0 forces a visit to 1 on the toggle. The jump cycle avoids 1."),
    "BranchOp.Possibly": branch("can_visit", "The toggle can visit 1. Only 0 and 2 are reachable by jumping."),
    "BranchOp.PossiblyNext": branch("immediate", "Both paths reach 1. Only the toggle reaches it on the next change."),
    "BranchOp.PotentiallyAlways": branch("safe_cycle", "The toggle permits a forever-small cycle. Every changing path of the jump visits 2."),
    "bounded.binary": branch("both_soon", "The split permits a change to each goal. The detour reaches 2 in one change but 1 only in two."),
    "bounded.possibly": branch("before_limit", "The toggle reaches 1 at the one-change deadline. The detour arrives one change late."),
    "ProbabilityOp.AlmostSurely": probability("certain", "Repeated draws hit 1 almost surely. A single draw can strand the process at 2."),
    "ProbabilityOp.PositivelyAll": probability("every_choice", "One draw gives every scheduler a chance at 1. An optional draw lets a scheduler wait forever."),
    "ProbabilityOp.PositivelyExists": probability("some_choice", "A scheduler can choose the optional draw. Drawing only 0 or 2 cannot hit 1."),
    "steps_to": branch("follows_toggle", "Each toggle edge belongs to the action. Jumping from 0 to 2 fails membership."),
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
}
require(BASELINE.keys().isdisjoint(CANDIDATES), "already registered")


def additions():
    return measured.additions() | {
        key: tuple((fixture(e.file), e.model + suffix) for suffix in ("_ok", "_bad"))
        for key, e in CANDIDATES.items()
    }


def files(entry):
    if entry == fixture("first/fair_ref"):
        return [entry, fixture("first/target")]
    return measured.files(entry)


# Bind the reachability arguments to the reviewed fixture bytes, including imports.
SOURCES = {
    "ci/language_coverage/sequence_functions.spock": "e144da7f676c4a1192acaaa30112856a648bc36d524ccbaac5738aa08283d4db",
    "ci/language_pairs/first/bound.spock": "aabb30dc986ab250ce97c254d6ce76b79874e2b42ab6fa620c052a538a0e6656",
    "ci/language_pairs/first/fair_ref.spock": "c72a1e2e4bf7d864039c2ceb0e4883e78c71a95c62858173affaea04eafdda22",
    "ci/language_pairs/first/target.spock": "3c9f9464b990e22da043ca5fa192a64656920bf4bd8a4c5df825d84dbe53223f",
    "ci/language_pairs/last/assumptions.spock": "b2defe0433241f059bf3485cb2c783e55e8ff606488627544c297b851941c1c0",
    "ci/language_pairs/last/atoms.spock": "4b6518eac4e117ae96ed2e69b29f0e22369caaa346fdcb456b742c1389ed6d2f",
    "ci/language_pairs/last/callback.spock": "9047092a58e791597e1e982e04b3d9976de90ca67d3be2a1582de5f08567d67f",
    "ci/language_pairs/last/chances.spock": "9532083777e1fcfe0e041785eefa6f48c9e42c80df8ec2132666e41eb92ed61c",
    "ci/language_pairs/last/cuts.spock": "6052727e4cb2424d0126c843effac9fa298928ef8fa634fc237c52013ca26b40",
    "ci/language_pairs/last/duties.spock": "1db01588d7abda6fa56e60b6cd2a8a785e8b4f52894a95e4562a77dc982c5406",
    "ci/language_pairs/last/handler.spock": "3db114eb00acc81571bf31f4ee2cfcc4433f5807c1119ad4bf1c3ab02887041d",
    "ci/language_pairs/last/paths.spock": "ece02acc5c28c5168a51bde3f273c18713bd535f4576855e0520d0254a2e5b13",
    "ci/language_pairs/last/schedule.spock": "fdd7579ae806cbd72badedeb91206faa9b05be70637853912a907bb29abceac7",
    "ci/language_pairs/last/trace.spock": "c784251633453a3f1034482f40925653d360978886e2ecbd43d4f3647aba9213",
    "ci/language_pairs/middle/refinement.spock": "56df32009db181a708d7042c0a5a3dd97871e3ed993df1be98c019ef75e706ad",
}

"""Mutation controls for the two projected answers, without invoking the CLI."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import unittest

from cases import BIN
from rank_evidence import ENTRY, validate_rank_pair
from validate import observation


def case(model: str, rank: str, statement: str, request: str) -> dict:
    """Shape retained by run.collect, with independent result and receipt copies."""
    entry = "ci/language_pairs/last/rank_controls.spock"
    selection = dict(model=model, property="finishes", eventuality="done", rank=rank, helper="advance",
                     fairness=3, properties=4, property_index=0, position=5, index=0)
    proof = dict(statement=statement, request=request, selection=selection)
    receipt = dict(statement="SourceStatementV11.Claim", request=request, projected_rank=deepcopy(proof))
    scope = dict(constraints=[], pending=[], omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]])
    result = dict(semantics="v1.1", engine="finite", status="verified-projected",
                  projected_rank=proof, receipt=receipt, scope=scope)
    record = dict(model=model, unsigned=True, experimental=True, result=result,
                  profile=["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"])
    attempt = dict(model=model, request=request, statement=receipt["statement"], status=result["status"],
                   route="whole", audit=1, replay=1, reason="projected: fairness@3, properties@4, rankings@5")
    return dict(command=[BIN, "check", entry, "--model", model],
                files={entry: sha256(Path(entry).read_bytes()).hexdigest()}, lowered=[None, None],
                stock=[0, dict(outcome={"kind": "ok"}, unchecked=[], trace=[])],
                answer=[0, record], attempts=[attempt])


class RankEvidence(unittest.TestCase):
    def setUp(self) -> None:
        self.decreasing = case("decreasing", "distance", "RankingStatementV11.Eventually.Certified", "ab" * 32)
        self.constant = case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "cd" * 32)
        self.failed = self.constant["answer"][1]["result"]

    def check_pair(self) -> None:
        observation(self.decreasing, ENTRY, "decreasing")
        observation(self.constant, ENTRY, "constant_rank")
        validate_rank_pair(self.decreasing, self.constant)

    def test_both_ordinary_goals_hold_despite_one_failed_decrease(self) -> None:
        original = deepcopy((self.decreasing, self.constant))
        self.check_pair()
        self.assertEqual((self.decreasing, self.constant), original)

    def test_empty_ordinary_traces_accept_explicit_null_loops(self) -> None:
        for control in (self.decreasing, self.constant):
            control["stock"][1]["back_to"] = None
        self.check_pair()

    def test_empty_ordinary_traces_cannot_loop(self) -> None:
        for control in (self.decreasing, self.constant):
            stock = control["stock"][1]
            for back_to in (0, False, 0.0, -1):
                with self.subTest(model=control["answer"][1]["model"], back_to=back_to):
                    stock["back_to"] = back_to
                    with self.assertRaises(ValueError):
                        self.check_pair()
            del stock["back_to"]

    def test_projected_rank_requires_whole_replay(self) -> None:
        for control in (self.decreasing, self.constant):
            attempt, = control["attempts"]
            for route in ("edge", "spansC", "spans", "slots", "orbit"):
                with self.subTest(model=attempt["model"], route=route):
                    control["attempts"] = [dict(attempt, route=route)]
                    with self.assertRaisesRegex(ValueError, "audit mismatch"):
                        self.check_pair()
            control["attempts"] = [attempt]

    def test_whole_replay_survives_compatible_retries_and_failed_progress(self) -> None:
        whole, = self.constant["attempts"]
        proposal = dict(whole, route="proposed")
        progress = dict(whole, route="progress", status="unverified", statement="-",
                        reason="no progress proof", audit=0, replay=0)
        for first, second in ((proposal, whole), (whole, proposal)):
            with self.subTest(first=first["route"]):
                self.constant["attempts"] = [first, second, progress]
                self.check_pair()

    def test_earlier_failed_whole_cannot_cover_a_different_selected_route(self) -> None:
        whole, = self.decreasing["attempts"]
        failed = dict(whole, status="unverified", statement="-", reason="timeout", audit=0, replay=0)
        self.decreasing["attempts"] = [failed, whole]
        self.check_pair()
        self.decreasing["attempts"][-1] = dict(whole, route="edge")
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            self.check_pair()

    def test_swapped_or_duplicate_cases(self) -> None:
        with self.assertRaises(ValueError):
            validate_rank_pair(self.constant, self.decreasing)
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.decreasing)

    def test_wrong_source_or_lowering(self) -> None:
        for change in (dict(files={}), dict(lowered=[None, "rejected"]), dict(command=[])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_rank_pair(self.decreasing, self.constant | change)

    def test_ordinary_goal_failure_is_a_different_control(self) -> None:
        self.constant["stock"] = [1, dict(outcome=dict(kind="property", name="State::finishes"),
                                          unchecked=[], trace=[{"state": {"n": 2}}])]
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.constant)

    def test_matching_copies_cannot_select_another_occurrence_or_goal(self) -> None:
        for field, value in dict(model="decreasing", fairness=4, properties=3, property_index=1,
                                 position=6, index=1, property="other", eventuality="starts",
                                 helper="next", rank="distance").items():
            changed = deepcopy(self.constant)
            result = changed["answer"][1]["result"]
            for owner in (result, result["receipt"]):
                owner["projected_rank"]["selection"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                validate_rank_pair(self.decreasing, changed)

    def test_integer_positions_are_type_sensitive(self) -> None:
        for owner in (self.failed, self.failed["receipt"]):
            owner["projected_rank"]["selection"]["index"] = False
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.constant)

    def test_either_missing_or_divergent_copy(self) -> None:
        for nested in (True, False):
            for missing in (True, False):
                changed = deepcopy(self.constant)
                result = changed["answer"][1]["result"]
                owner = result["receipt"] if nested else result
                if missing:
                    del owner["projected_rank"]
                else:
                    owner["projected_rank"]["request"] = "ab" * 32
                with self.subTest(nested=nested, missing=missing), self.assertRaises(ValueError):
                    validate_rank_pair(self.decreasing, changed)

    def test_matching_proofs_cannot_swap_rank_outcomes(self) -> None:
        for control, wrong in ((self.decreasing, "Failed"), (self.constant, "Certified")):
            changed = deepcopy(control)
            result = changed["answer"][1]["result"]
            for owner in (result, result["receipt"]):
                owner["projected_rank"]["statement"] = f"RankingStatementV11.Eventually.{wrong}"
            pair = (changed, self.constant) if control is self.decreasing else (self.decreasing, changed)
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                validate_rank_pair(*pair)

    def test_all_three_omissions_stay_in_order_at_their_source_positions(self) -> None:
        omitted = self.failed["scope"]["omitted"]
        for i, (name, position) in enumerate(omitted):
            for replacement in ([], [[name, position + 1]], [["other", position]], [[name, float(position)]]):
                self.failed["scope"]["omitted"] = omitted[:i] + replacement + omitted[i + 1:]
                with self.subTest(name=name, replacement=replacement), self.assertRaises(ValueError):
                    validate_rank_pair(self.decreasing, self.constant)
        self.failed["scope"]["omitted"] = omitted[::-1]
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.constant)

    def test_no_extra_constraints_or_pending_settings(self) -> None:
        scope = self.failed["scope"]
        for change in (dict(constraints=[["constraints", 6]]), dict(pending=[1])):
            self.failed["scope"] = scope | change
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_rank_pair(self.decreasing, self.constant)

    def test_request_must_match_separate_attempt_and_be_distinct(self) -> None:
        for digest, replace_attempt in (("ef" * 32, False), ("ab" * 32, True), ("bad", True)):
            changed = deepcopy(self.constant)
            result = changed["answer"][1]["result"]
            result["receipt"]["request"] = digest
            for owner in (result, result["receipt"]):
                owner["projected_rank"]["request"] = digest
            if replace_attempt:
                changed["attempts"][0]["request"] = digest
            with self.subTest(digest=digest), self.assertRaises(ValueError):
                validate_rank_pair(self.decreasing, changed)

    def test_empty_attempts_or_wrong_receipt_digest(self) -> None:
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.constant | {"attempts": []})
        self.failed["receipt"]["request"] = "ab" * 32
        with self.assertRaises(ValueError):
            validate_rank_pair(self.decreasing, self.constant)

    def test_failed_decrease_cannot_answer_the_eventuality(self) -> None:
        for change in (dict(status="refuted"), dict(status="verified-full"),
                       dict(status="verified-full-constrained"), dict(temporal={}),
                       dict(failure={"propertyFalse": {"index": 0, "position": 4}})):
            self.constant["answer"][1]["result"] = self.failed | change
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_rank_pair(self.decreasing, self.constant)


if __name__ == "__main__":
    unittest.main()

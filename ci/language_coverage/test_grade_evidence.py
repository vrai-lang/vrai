"""Mutate completed packets, independently of the live collector's checks."""
from contextlib import redirect_stderr
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
import sys
import unittest

from cases import BIN
from grade_evidence import validate_packet

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "language_pairs/last"))
from test_grade_controls import GradeCapture, TOOLS

REVISION = "a" * 40


class GradeEvidence(GradeCapture, unittest.TestCase):
    def setUp(self):
        super().setUp()
        self.competing()
        self.confirmation()
        self.confirmation("step_ok")
        stdout = StringIO()
        self.export(stdout)
        self.text = stdout.getvalue()
        self.packet = json.loads(self.text)

    def reject(self, packet):
        with redirect_stderr(StringIO()), self.assertRaises(ValueError):
            validate_packet(json.dumps(packet), REVISION, TOOLS)

    def test_retains_ten_requests_five_matches_and_five_mismatches(self):
        data = validate_packet(self.text, REVISION, TOOLS)
        self.assertEqual(data, self.packet)
        matches, mismatches, requests = set(), set(), set()
        for pair in data["pairs"].values():
            for suffix in ("ok", "bad"):
                case = pair[suffix]
                proof = case["graded"]["test_grade"]
                requests.add(proof["request"])
                group = matches if proof["grade"]["matched"] else mismatches
                group.add(case["raw"]["model"])
        self.assertEqual(len(requests), 10)
        self.assertEqual(matches, {"success_ok", "live_bad", "invariant_bad", "step_bad", "property_bad"})
        self.assertEqual(mismatches, {"success_bad", "live_ok", "invariant_ok", "step_ok", "property_ok"})

    def test_strict_keys_and_numbers_at_every_depth(self):
        for before, after in [('"pairs":', '"pairs":{},"pairs":'),
                              ('"slot":0', '"slot":1,"slot":0'),
                              ('"processes":1', '"processes":1,"processes":1'),
                              ('"generated":3', '"generated":3.0'),
                              ('"generated":3', '"generated":3e0'),
                              ('"generated":3', '"generated":NaN'),
                              ('"generated":3', '"generated":Infinity')]:
            with self.subTest(after=after):
                changed = self.text.replace(before, after, 1)
                self.assertNotEqual(changed, self.text)
                with self.assertRaisesRegex(ValueError, "duplicate|non-integer"):
                    validate_packet(changed, REVISION, TOOLS)

    def test_requires_independent_revision_tools_and_exact_profiles(self):
        for revision, tools in (("b" * 40, TOOLS), (REVISION, TOOLS | {BIN: "f" * 64})):
            with self.subTest(revision=revision), self.assertRaises(ValueError):
                validate_packet(self.text, revision, tools)
        for key, value in (("run", ""), ("run", 0), ("diagnostic", "rank-controls"),
                           ("flags", []), ("grade_flag", ""), ("profiles", []), ("ordinary", [])):
            with self.subTest(key=key):
                self.reject(self.packet | {key: value})
        for tools in ({}, TOOLS | {"lean": True}, TOOLS | {"other": "0" * 64}):
            with self.subTest(tools=tools), self.assertRaises(ValueError):
                validate_packet(json.dumps(self.packet | {"tools": tools}), REVISION, tools)

    def test_requires_each_side_exactly_once_and_no_other_grades(self):
        for stem in self.packet["pairs"]:
            for key in ("ok", "bad", "source", "sha256", "files"):
                with self.subTest(stem=stem, key=key):
                    packet = deepcopy(self.packet)
                    del packet["pairs"][stem][key]
                    self.reject(packet)
        for extra in ("empty_init", "assumption", "chance.retry"):
            packet = deepcopy(self.packet)
            packet["pairs"][extra] = packet["pairs"]["live"]
            self.reject(packet)
        packet = deepcopy(self.packet)
        del packet["pairs"]["step"]
        self.reject(packet)

    def test_rechecks_checkout_graph_even_if_two_source_digests_agree(self):
        for extra in (True, False):
            packet = deepcopy(self.packet)
            pair = packet["pairs"]["live"]
            if extra:
                pair["files"]["foreign.spock"] = "c" * 64
            else:
                pair["sha256"] = pair["files"][pair["source"]] = "d" * 64
            self.reject(packet)

    def test_globally_reused_request_despite_consistent_receipts_and_logs(self):
        one, other = (self.packet["pairs"][stem]["bad"]["test_grade"]["request"]
                      for stem in ("invariant", "property"))
        with self.assertRaisesRegex(ValueError, "duplicate grade request"):
            validate_packet(self.text.replace(one, other), REVISION, TOOLS)

    def test_each_real_exit_and_the_ordinary_assessment_are_required(self):
        for key in ("ordinary_exit", "raw_exit", "graded_exit"):
            for value in (0, True, 1.0, None):
                with self.subTest(key=key, value=value):
                    packet = deepcopy(self.packet)
                    packet["pairs"]["success"]["bad"][key] = value
                    self.reject(packet)
        for key, value in (("expected", "deadlock"), ("expectation_matched", 1), ("passed", False),
                           ("unchecked", ["unit"]), ("outcome", {"kind": "ok"}), ("trace", []),
                           ("model", "step_ok"), ("distinct", True), ("distinct_by_depth", [True]),
                           ("distinct_by_depth", None), ("spec", "wrong.spock")):
            with self.subTest(key=key, value=value):
                packet = deepcopy(self.packet)
                packet["pairs"]["step"]["bad"]["ordinary"][key] = value
                self.reject(packet)

    def test_rejects_contradictory_ordinary_search_evidence(self):
        side = self.packet["pairs"]["step"]["bad"]
        self.assertEqual([step["state"]["n"] for step in side["ordinary"]["trace"]], [0, 2])
        for key, value, reason in [
            ("generated", 0, "inconsistent ordinary search counts"),
            ("distinct", 0, "inconsistent ordinary search counts"),
            ("generated", 1, "inconsistent ordinary search counts"),
            ("depth", 0, "inconsistent ordinary search counts"),
            ("depth", 3, "inconsistent ordinary search counts"),
            ("distinct_by_depth", [2, 1], "decreasing ordinary distinct_by_depth"),
            ("distinct_by_depth", [1, 3], "invalid ordinary distinct_by_depth"),
            ("distinct_by_depth", [0], "invalid ordinary distinct_by_depth"),
            ("distinct_by_depth", [1, 2, 2], "invalid ordinary distinct_by_depth"),
            ("test_grade", side["test_grade"], "unexpected ordinary test_grade"),
            ("test_grade", None, "unexpected ordinary test_grade"),
        ]:
            with self.subTest(key=key, value=value):
                packet = deepcopy(self.packet)
                packet["pairs"]["step"]["bad"]["ordinary"][key] = value
                with self.assertRaisesRegex(ValueError, f"step_bad: {reason}"):
                    validate_packet(json.dumps(packet), REVISION, TOOLS)

    def test_early_failure_allows_missing_or_partial_depth_counts(self):
        ordinary = self.packet["pairs"]["step"]["bad"]["ordinary"]
        ordinary.update(generated=2, distinct=2)
        self.assertNotIn("distinct_by_depth", ordinary)
        self.assertEqual(validate_packet(json.dumps(self.packet), REVISION, TOOLS), self.packet)
        ordinary["distinct_by_depth"] = [1]
        self.assertEqual(validate_packet(json.dumps(self.packet), REVISION, TOOLS), self.packet)

    def test_matching_raw_and_graded_replies_cannot_relabel_model_verdict(self):
        for field, value in (("status", "assumptions-refuted"), ("engine", "induction"),
                             ("states", True), ("failure", {"predicateFalse": {"slot": False}}),
                             ("scope", {"omitted": [["expect", 3]], "constraints": [], "pending": [0]})):
            with self.subTest(field=field):
                packet = deepcopy(self.packet)
                side = packet["pairs"]["invariant"]["bad"]
                for call in ("raw", "graded"):
                    side[call]["result"][field] = value
                self.reject(packet)
        for call in ("raw", "graded"):
            packet = deepcopy(self.packet)
            packet["pairs"]["success"]["bad"][call]["unsigned"] = 1
            self.reject(packet)

    def set_property_witness(self, count: int, states: list[int], back: int | None) -> None:
        for key in ("raw", "graded"):
            result = self.packet["pairs"]["property"]["bad"][key]["result"]
            result["states"] = count
            result["temporal"]["lasso"] = dict(states=[dict(n=n) for n in states], back=back)

    def test_ordinary_stutter_and_checked_lasso_have_distinct_loop_encodings(self):
        side = self.packet["pairs"]["property"]["bad"]
        ordinary = side["ordinary"]
        self.assertEqual(ordinary["back_to"], 1)
        self.assertIsNone(side["raw"]["result"]["temporal"]["lasso"]["back"])
        self.assertEqual(validate_packet(json.dumps(self.packet), REVISION, TOOLS), self.packet)
        del ordinary["back_to"]
        self.reject(self.packet)
        for invalid in (True, 2):
            ordinary["back_to"] = invalid
            self.reject(self.packet)
        ordinary["back_to"] = 0
        self.reject(self.packet)
        ordinary["back_step"] = dict(action="State::jump", args=[])
        self.reject(self.packet)
        for back in (False, 1, 2, -1):
            self.set_property_witness(2, [0, 2], back)
            self.reject(self.packet)
        self.set_property_witness(2, [0, 2], 0)
        self.assertEqual(validate_packet(json.dumps(self.packet), REVISION, TOOLS), self.packet)
        ordinary["back_step"]["action"] = "State::stop"
        self.reject(self.packet)

    def test_jump_back_then_stutter_counts_the_returned_state(self):
        ordinary = self.packet["pairs"]["property"]["bad"]["ordinary"]
        ordinary["trace"].append(dict(action="State::jump", args=[], state=dict(n=0)))
        ordinary.update(back_to=2, distinct=2, distinct_by_depth=[1, 2])
        self.set_property_witness(3, [0, 2, 0], None)
        self.assertEqual(validate_packet(json.dumps(self.packet), REVISION, TOOLS), self.packet)
        for count, states, back in [(2, [0, 2, 0], None), (2, [0, 2], None),
                                    (3, [0, 2, 2], None), (3, [0, 2, 0], 0)]:
            with self.subTest(count=count, states=states, back=back):
                self.set_property_witness(count, states, back)
                self.reject(self.packet)
        # Even coordinated changes cannot pad the cycle or add another jump.
        ordinary.update(back_to=1, back_step=dict(action="State::jump", args=[]))
        self.set_property_witness(3, [0, 2, 0], 1)
        self.reject(self.packet)
        del ordinary["back_step"]
        ordinary["trace"].append(deepcopy(ordinary["trace"][1]))
        ordinary["back_to"] = 3
        self.set_property_witness(4, [0, 2, 0, 2], None)
        self.reject(self.packet)

    def test_raw_mismatch_names_all_changed_missing_and_extra_fields_with_json_types(self):
        side = self.packet["pairs"]["property"]["bad"]
        for call in ("raw", "graded"):
            result = side[call]["result"]
            result["states"] = 3
            result["temporal"]["lasso"]["states"][0]["n"] = False
            result["temporal"]["lasso"]["states"].append(dict(n=0))
            del result["temporal"]["lasso"]["back"]
            result["scope"]["pending"].append("unexpected")
        with self.assertRaises(ValueError) as error:
            validate_packet(json.dumps(self.packet), REVISION, TOOLS)
        for detail in ("property_bad: wrong raw verdict", "$.states expected 2, got 3",
                       "$.temporal.lasso.states[0].n expected 0, got false",
                       '$.temporal.lasso.states[2] expected <missing>, got {"n": 0}',
                       "$.temporal.lasso.back expected null, got <missing>",
                       '$.scope.pending[0] expected <missing>, got "unexpected"'):
            self.assertIn(detail, str(error.exception))

    def test_coordinated_wrong_target_name_occurrence_and_boolean_slots(self):
        for field, value in (("slot", False), ("slot", 1), ("position", 4), ("matched", 1),
                             ("setting", "invariants"), ("occurrence", dict(position=2, index=False)),
                             ("actual", dict(kind="step_property", name="Other::unit")),
                             ("expected", dict(kind="step_property", name=None))):
            with self.subTest(field=field):
                packet = deepcopy(self.packet)
                side = packet["pairs"]["step"]["bad"]
                for proof in (side["test_grade"], side["graded"]["test_grade"]):
                    (proof if field == "slot" else proof["grade"])[field] = value
                self.reject(packet)
        for stem in ("step", "property"):
            packet = deepcopy(self.packet)
            side = packet["pairs"][stem]["bad"]
            for call in ("raw", "graded"):
                result = side[call]["result"]
                if stem == "step":
                    result["step_properties"]["names"] = ["other"]
                else:
                    result["temporal"]["properties"][0]["position"] = 1
                    result["failure"]["propertyFalse"]["position"] = 1
            for proof in (side["test_grade"], side["graded"]["test_grade"]):
                proof["grade"]["occurrence"]["position"] = 1
            self.reject(packet)

    def test_changed_terminal_attempt_and_stale_selected_copies(self):
        for call, selected in (("raw_attempts", "raw_attempt"), ("graded_attempts", "attempt")):
            for change in ("timeout", "route", "stale", "replay", "audit", "missing", "statement"):
                with self.subTest(call=call, change=change):
                    packet = deepcopy(self.packet)
                    side = packet["pairs"]["step"]["ok"]
                    rows = side[call]
                    if change == "timeout":
                        rows.append(dict(rows[-1], status="unverified", statement="-"))
                    elif change == "route":
                        rows[-1]["route"] = "proposed"
                    elif change == "stale":
                        side[selected] = rows[0]
                    elif change == "missing":
                        rows.clear()
                    elif change == "statement":
                        rows[-1]["statement"] = "SourceStatementV11.Claim"
                    else:
                        rows[-1][change]["processes"] = 0
                        side[selected] = rows[-1]
                    self.reject(packet)

    def test_matching_calls_cannot_hide_wrong_final_route_or_untyped_costs(self):
        for change in ("route", "replay", "proposal", "cost", "extra"):
            with self.subTest(change=change):
                packet = deepcopy(self.packet)
                side = packet["pairs"]["property"]["bad"]
                for key in ("raw_attempts", "graded_attempts"):
                    row = side[key][-1]
                    if change == "route":
                        row["route"] = "whole"
                    elif change == "replay":
                        row["replay"]["processes"] = True
                    elif change == "proposal":
                        row["proposal"] = dict(processes=False)
                    elif change == "cost":
                        row["audit"]["cpu_s"] = False
                    else:
                        row["omitted"] = [["expect", 3]]
                side["raw_attempt"] = side["raw_attempts"][-1]
                side["attempt"] = side["graded_attempts"][-1]
                self.reject(packet)

    def test_only_the_exact_later_non_improving_property_proposal_is_allowed(self):
        for omitted in ([["properties", 2]], [["expect", 3], ["properties", 2]]):
            packet = deepcopy(self.packet)
            for call in ("raw_attempts", "graded_attempts"):
                packet["pairs"]["property"]["ok"][call][1]["omitted"] = omitted
            self.assertEqual(validate_packet(json.dumps(packet), REVISION, TOOLS), packet)
        for change in ("improves", "wrong occurrence", "timeout", "unaudited", "stale", "wrong request"):
            with self.subTest(change=change):
                packet = deepcopy(self.packet)
                side = packet["pairs"]["property"]["ok"]
                for call, selected in (("raw_attempts", "raw_attempt"), ("graded_attempts", "attempt")):
                    whole, proposal = side[call]
                    if change == "improves":
                        proposal["omitted"] = []
                    elif change == "wrong occurrence":
                        proposal["omitted"] = [["properties", True]]
                    elif change == "timeout":
                        proposal.update(status="unverified", statement="-", reason="timeout")
                    elif change == "unaudited":
                        proposal["audit"]["processes"] = False
                    elif change == "stale":
                        side[selected] = proposal
                    else:
                        proposal["request"] = "e" * 64
                self.reject(packet)


if __name__ == "__main__":
    unittest.main(verbosity=2)

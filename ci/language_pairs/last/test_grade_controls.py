"""Exercise the live pair exporter with synthetic responses at the CLI boundary."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import grade_controls
import grades
from test_grades import BOUNDED, DEADLOCK, OK, SMALL, UNIT, certificate, proof, report


def request(model):
    return sha256(model.encode()).hexdigest()


class GradePairs(unittest.TestCase):
    def setUp(self):
        self.outputs = {}
        self.logs = {}
        for stem, expected, bug, duty, failure in [
            ("success", OK, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            ("live", DEADLOCK, DEADLOCK, None, "deadlock"),
            ("invariant", SMALL, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            ("step", UNIT, UNIT, "step_properties", {"stepPropertyFalse": {"slot": 0}}),
            ("property", BOUNDED, BOUNDED, "properties", {"propertyFalse": {"position": 2, "index": 0}}),
        ]:
            for suffix, code, actual in [("ok", 0, OK), ("bad", 1, bug)]:
                model = f"{stem}_{suffix}"
                matched = expected == actual
                raw = dict(certificate(failure if code else None), model=model)
                statement = {"step": "Step", "property": "Temporal"}.get(stem, "Source") + "StatementV11.Claim"
                raw["result"]["receipt"] = dict(request=request(model), statement=statement)
                grade = proof(expected, actual, matched, duty if code else None)
                grade["request"] = request(model)
                answer = dict(deepcopy(raw), test_grade=grade)
                self.outputs[model] = {("--json", "--no-cache"): report(actual, matched),
                                       tuple(grades.FLAGS): (code, raw),
                                       (*grades.FLAGS, grades.GRADE): (code, answer)}
                self.logs[model] = dict(model=model, request=request(model), statement=statement,
                                        status=raw["result"]["status"], audit=dict(processes=1),
                                        replay=dict(processes=1))

    def check(self, source, model, *args):
        self.assertEqual(source, grades.DEADLOCK if model.startswith("live_") else grades.EXPECT)
        self.assertIn(f"model {model} ", source.read_text())
        if args != ("--json", "--no-cache") and model in self.logs:
            with Path(os.environ["SPOCK_SOURCE_COSTS"]).open("a") as log:
                print(json.dumps(self.logs[model]), file=log)
        return self.outputs[model][args]

    def answer(self, model):
        return self.outputs[model][(*grades.FLAGS, grades.GRADE)][1]

    def raw(self, model):
        return self.outputs[model][tuple(grades.FLAGS)][1]

    def export(self, stdout):
        with patch.object(grades, "check", self.check), patch.object(grade_controls, "BIN", __file__), \
                patch.object(grade_controls, "DUMPS", []), redirect_stdout(stdout), redirect_stderr(StringIO()):
            grade_controls.main("a" * 40)

    def rejected(self):
        stdout = StringIO()
        with self.assertRaises(ValueError):
            self.export(stdout)
        self.assertEqual(stdout.getvalue(), "")

    def test_complete_artifact_keeps_raw_exits_and_mismatches(self):
        stdout = StringIO()
        self.export(stdout)
        data = json.loads(stdout.getvalue())
        self.assertEqual(data["revision"], "a" * 40)
        self.assertEqual(data["tools"], {__file__: sha256(Path(__file__).read_bytes()).hexdigest()})
        self.assertEqual(set(data["pairs"]), {"success", "live", "invariant", "step", "property"})
        for stem, pair in data["pairs"].items():
            source = grades.DEADLOCK if stem == "live" else grades.EXPECT
            self.assertEqual(pair["source"], str(source))
            self.assertEqual(pair["sha256"], sha256(source.read_bytes()).hexdigest())
            for suffix, code in [("ok", 0), ("bad", 1)]:
                model = f"{stem}_{suffix}"
                side = pair[suffix]
                self.assertEqual(side["raw"], self.raw(model))
                self.assertEqual(side["test_grade"], self.answer(model)["test_grade"])
                self.assertEqual(side["attempt"], self.logs[model])
                self.assertEqual(side["raw_exit"], code)
                matched = (stem == "success") == (suffix == "ok")
                self.assertIs(side["test_grade"]["grade"]["matched"], matched)
                self.assertEqual(side["ordinary_exit"], int(not matched))

    def test_swapped_requests_even_when_both_responses_agree(self):
        for model, other in [("live_ok", "live_bad"), ("live_bad", "live_ok")]:
            self.raw(model)["result"]["receipt"]["request"] = request(other)
            self.answer(model)["result"]["receipt"]["request"] = request(other)
            self.answer(model)["test_grade"]["request"] = request(other)
        self.rejected()

    def test_duplicate_request_even_in_attempt_log(self):
        model = "invariant_bad"
        duplicate = request("success_bad")
        self.raw(model)["result"]["receipt"]["request"] = duplicate
        self.answer(model)["result"]["receipt"]["request"] = duplicate
        self.answer(model)["test_grade"]["request"] = duplicate
        self.logs[model]["request"] = duplicate
        self.rejected()

    def test_missing_last_grade_never_publishes_a_prefix(self):
        del self.answer("property_bad")["test_grade"]
        self.rejected()

    def test_missing_attempts_for_last_side(self):
        del self.logs["property_bad"]
        self.rejected()

    def test_wrong_side_even_with_correct_outcome(self):
        for response in [self.raw("step_ok"), self.answer("step_ok")]:
            response["model"] = "property_ok"
        self.rejected()

    def test_consistently_shifted_predicate_slot(self):
        for response in [self.raw("success_bad"), self.answer("success_bad")]:
            response["result"]["failure"]["predicateFalse"]["slot"] = 1
        grade = self.answer("success_bad")["test_grade"]
        grade["slot"] = grade["grade"]["occurrence"]["index"] = 1
        self.rejected()

    def test_consistently_shifted_property_position(self):
        for response in [self.raw("property_bad"), self.answer("property_bad")]:
            response["result"]["failure"]["propertyFalse"]["position"] = 1
        self.answer("property_bad")["test_grade"]["grade"]["occurrence"]["position"] = 1
        self.rejected()

    def test_shifted_expectation_and_omission(self):
        for position in [4, True, 3.0]:
            with self.subTest(position=position):
                for response in [self.raw("live_ok"), self.answer("live_ok")]:
                    response["result"]["scope"]["omitted"][0][1] = position
                self.answer("live_ok")["test_grade"]["grade"]["position"] = position
                self.rejected()

    def test_boolean_slot_and_noninteger_position(self):
        grade = self.answer("step_bad")["test_grade"]
        grade["slot"] = False
        self.rejected()
        grade["slot"] = 0
        grade["grade"]["occurrence"]["position"] = 2.0
        self.rejected()

    def test_wrong_duty(self):
        self.answer("invariant_bad")["test_grade"]["grade"]["setting"] = "inductive"
        self.rejected()

    def test_changed_raw_result_or_exit(self):
        self.raw("live_bad")["result"]["states"] = 3
        self.rejected()
        self.raw("live_bad")["result"]["states"] = 2
        self.outputs["live_bad"][tuple(grades.FLAGS)] = (0, self.raw("live_bad"))
        self.rejected()

    def test_mismatch_cannot_be_reported_as_a_match(self):
        self.answer("property_ok")["test_grade"]["grade"]["matched"] = True
        self.rejected()

    def test_missing_audit(self):
        self.logs["property_bad"]["audit"]["processes"] = 0
        self.rejected()


if __name__ == "__main__":
    unittest.main(verbosity=2)

"""Compare archived option.present attempts with the paired receipt contract."""
from copy import deepcopy
import subprocess
import unittest

from candidate_checks import audited
from cases import HERE
from validate import evaluate, read_evidence


class FinalAttempt(unittest.TestCase):
    def test_option_present_requires_a_string_request(self):
        evidence = read_evidence()
        key = "option.present"
        for index, case in enumerate(evidence["cases"][key]):
            with self.subTest(model=case["answer"][1]["model"]):
                data = deepcopy(evidence)
                changed = data["cases"][key][index]
                request = int("1" * 64)
                changed["answer"][1]["result"]["receipt"]["request"] = request
                for attempt in changed["attempts"]:
                    attempt["request"] = request
                with self.assertRaisesRegex(ValueError, "^invalid request digest$"):
                    evaluate(data)

    def test_option_present_rejects_another_attempt_request(self):
        data = read_evidence()
        good, bad = data["cases"]["option.present"]
        good["attempts"][0]["request"] = bad["attempts"][0]["request"]
        with self.assertRaisesRegex(ValueError, "^attempt for another request$"):
            evaluate(data)

    def test_empty_and_invariant_or_step_traces_have_no_loop(self):
        evidence = read_evidence()
        for key, index in (("option.present", 0), ("option.present", 1),
                           ("step.change", 0), ("step.change", 1), ("branch.recover", 0)):
            case = evidence["cases"][key][index]
            self.assertNotIn("back_to", case["stock"][1])
            self.assertEqual(evaluate(evidence)[key][0], "checked")
            for back_to in (None, 0, False, 0.0):
                with self.subTest(key=key, index=index, back_to=back_to):
                    data = deepcopy(evidence)
                    data["cases"][key][index]["stock"][1]["back_to"] = back_to
                    if back_to is None:
                        self.assertEqual(evaluate(data)[key][0], "checked")
                    else:
                        with self.assertRaisesRegex(ValueError, "^unexpected Rust loop$"):
                            evaluate(data)

    def test_option_present_requires_literal_true_flags(self):
        evidence = read_evidence()
        key = "option.present"
        self.assertEqual(evaluate(evidence)[key][0], "checked")
        for index, case in enumerate(evidence["cases"][key]):
            record = case["answer"][1]
            for flag in ("unsigned", "experimental"):
                self.assertIs(record[flag], True)
                for value in (1, 1.0, False):
                    with self.subTest(model=record["model"], flag=flag, value=value):
                        data = deepcopy(evidence)
                        data["cases"][key][index]["answer"][1][flag] = value
                        with self.assertRaisesRegex(ValueError, "^wrong envelope$"):
                            evaluate(data)

    def test_option_present(self):
        evidence = read_evidence()
        key = "option.present"
        good, bad = evidence["cases"][key]
        success, = good["attempts"]
        refutation, = bad["attempts"]
        contradiction = dict(refutation, model=success["model"], request=success["request"])
        timeout = dict(success, status="unverified", reason="resource timeout",
                       statement="-", route="-", audit=0, replay=0)
        histories = [
            ("baseline", [success], None),
            ("append timeout", [success, timeout], "multiple verdicts"),
            ("append failed audit", [success, dict(success, audit=0)], "multiple verdicts"),
            ("prepend refutation", [contradiction, success], "multiple verdicts"),
            ("lone timeout", [timeout], "audit mismatch"),
            ("retry succeeds", [timeout, success], None),
        ]
        for label, attempts, expected_error in histories:
            with self.subTest(history=label):
                data = deepcopy(evidence)
                case = data["cases"][key][0]
                case["attempts"] = [attempt.copy() for attempt in attempts]
                try:
                    category, explanation = evaluate(data)[key]
                except ValueError as error:
                    category, explanation = "rejected", str(error)

                result = case["answer"][1]["result"]
                try:
                    audited(case, "option", result, "SourceStatementV11.Claim", {"proposed"})
                except ValueError as error:
                    paired_error = str(error)
                else:
                    paired_error = None

                self.assertEqual(paired_error, expected_error)
                self.assertEqual(category, "rejected" if expected_error else "checked")
                if expected_error:
                    self.assertEqual(explanation, expected_error)

    def test_finite_retry_requires_both_audits(self):
        for key in ("constraint.edge", "branch.recover", "chance.retry", "fair.moves"):
            for index in (0, 1):
                with self.subTest(key=key, index=index):
                    data = read_evidence()
                    attempts = data["cases"][key][0]["attempts"]
                    self.assertEqual([a["route"] for a in attempts[:2]], ["proposed", "whole"])
                    attempts[index]["replay"] = 0
                    error = "multiple verdicts" if index == 0 else "audit mismatch"
                    with self.assertRaisesRegex(ValueError, error):
                        evaluate(data)

    def test_projected_retry_matches_omissions_in_either_order(self):
        for finite_first in (False, True):
            with self.subTest(finite_first=finite_first):
                data = read_evidence()
                case = data["cases"]["fair.moves"][0]
                proposal, finite, progress = case["attempts"]
                if finite_first:
                    case["attempts"] = [finite, proposal, progress]
                self.assertEqual(evaluate(data)["fair.moves"][0], "partial")
                proposal["reason"] = proposal["reason"].replace("properties@3", "properties@4")
                with self.assertRaisesRegex(ValueError, "multiple verdicts"):
                    evaluate(data)

    def test_optimized_report_fails_closed(self):
        proc = subprocess.run(["python3", "-B", "-OO", HERE / "report.py"],
                              capture_output=True, text=True)
        print(f"-OO exit={proc.returncode}, stderr={proc.stderr!r}", flush=True)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stderr.strip(), "corpus checks require assertions")
        self.assertEqual(proc.stdout, "")


if __name__ == "__main__":
    unittest.main(verbosity=2)

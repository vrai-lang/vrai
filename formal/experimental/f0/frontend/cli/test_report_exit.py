"""Ordinary suite reports must agree with the process that produced them."""
import json
import subprocess
import unittest
from unittest.mock import patch

from exercise import Exercise


OK = {"kind": "ok"}
BROKEN = {"kind": "invariant", "name": "State::small"}
EMPTY = {"kind": "error", "cause": "empty_init", "message": "no initial state", "location": None}


def report(outcome: dict, expected: str | None, matched: bool, **changes: object) -> dict:
    row = dict(version=1, spec="counter.spock", model="counter", outcome=outcome,
               expected=expected, expectation_matched=matched, passed=matched,
               distinct=1, generated=1, depth=1, seconds=0.001, unchecked=[], trace=[], warnings=[])
    if outcome == BROKEN:
        row["trace"] = [dict(action=None, args=[], state={"n": 2})]
    row.update(changes)
    return row


class ReportExit(unittest.TestCase):
    def read(self, stdout: bytes, code: int | float) -> dict:
        # Avoid building the Lean library. Only the process boundary is simulated.
        exercise = Exercise.__new__(Exercise)
        exercise.binary = "spock"
        child = subprocess.CompletedProcess(["spock"], code, stdout)
        with patch("exercise.subprocess.run", return_value=child):
            return exercise.report("counter.spock", "counter")

    def test_matched_report_cannot_hide_process_failure(self) -> None:
        stdout = json.dumps(report(BROKEN, "invariant(State::small)", True)).encode()
        for code in (-9, 2, 150):
            with self.subTest(code=code), self.assertRaises(AssertionError):
                self.read(stdout, code)

    def test_missed_expectation_cannot_exit_zero(self) -> None:
        with self.assertRaises(AssertionError):
            self.read(json.dumps(report(OK, "invariant(State::small)", False)).encode(), 0)

    def test_single_case_grades(self) -> None:
        skipped = dict(version=1, spec="counter.spock", model="counter", expected="ok",
                       outcome=dict(kind="skipped", reason="check = false"), expectation_matched=False, passed=False)
        error = report(dict(kind="error", message="parse error", location=None), None, False,
                       model=None, distinct=0, generated=0, depth=0, seconds=0.0)
        del error["warnings"]
        for row, code in [
            (report(OK, "ok", True), 0),
            (report({"kind": "deadlock"}, "deadlock", True), 0),
            (report(BROKEN, "invariant", True), 0),
            (report(BROKEN, "invariant(State::small)", True), 0),
            (report(EMPTY, "empty_init", True), 0),
            (report(OK, "empty_init", False), 1),
            (report(BROKEN, "ok", False), 1),
            (report(BROKEN, "invariant(State::other)", False), 1),
            (report(OK, "ok", False, unchecked=["progress"]), 15),
            (report(BROKEN, "invariant", False, unchecked=["progress"]), 15),
            (skipped, 15),
            (report(EMPTY, "ok", False), 150),
            (report(EMPTY, "empty_init", False, unchecked=["progress"]), 150),
            (report(dict(EMPTY, cause="undefined", message="overflow"), "empty_init", False), 150),
            (error, 150),
            (dict(error, model="counter"), 150),
        ]:
            stdout = json.dumps(row).encode()
            with self.subTest(row=row):
                self.assertEqual(self.read(stdout, code), row)
                for wrong in (0, 1, 15, 150, False, True, float(code)):
                    if type(wrong) is int and wrong == code:
                        continue
                    with self.subTest(wrong=wrong), self.assertRaises(AssertionError):
                        self.read(stdout, wrong)

    def test_malformed_or_contradictory_report(self) -> None:
        good = report(OK, "ok", True)
        for field in ("expected", "expectation_matched", "passed", "unchecked", "model", "outcome", "trace", "version"):
            partial = good.copy()
            del partial[field]
            with self.subTest(missing=field), self.assertRaises(AssertionError):
                self.read(json.dumps(partial).encode(), 0)
        for row, code in [
            ([], 0), ({}, 0), (dict(good, outcome=None), 0), (dict(good, model="other"), 0),
            (dict(good, spec="other.spock"), 0), (dict(good, version=True), 0),
            (dict(good, passed=1), 0), (dict(good, expectation_matched=1.0), 0),
            (dict(good, passed=False), 0), (dict(good, unchecked=""), 0),
            (dict(good, expected=None), 0), (dict(good, unchecked=["pending"]), 0),
            (report(OK, "invariant", True), 0), (report(OK, "ok", False), 1),
            (report(BROKEN, "invariant(State::other)", True), 0),
            (report({"kind": "invariant"}, "invariant", True), 0),
            (report({"kind": "error"}, "ok", False), 150),
            (report(EMPTY, None, False), 150),
            (report(dict(EMPTY, cause="unknown"), "ok", False), 150),
            (report({"kind": "unknown"}, "ok", False), 1),
            (report(OK, "unknown", False), 1),
        ]:
            with self.subTest(row=row), self.assertRaises(AssertionError):
                self.read(json.dumps(row).encode(), code)

    def test_requires_one_complete_json_document(self) -> None:
        stdout = json.dumps(report(OK, "ok", True)).encode()
        for invalid in (b"", stdout[:-1], stdout + b"\n" + stdout):
            with self.subTest(invalid=invalid), self.assertRaises(json.JSONDecodeError):
                self.read(invalid, 0)


if __name__ == "__main__":
    unittest.main()

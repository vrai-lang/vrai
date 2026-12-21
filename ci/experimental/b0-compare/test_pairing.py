"""Controls for the pairing logic: it must accept agreement and name each kind of disagreement."""
import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest

import compare
from pairing import pair, verify

REPORT = dict(verdict="certified", exit=0, engine=dict(exit=0), claim=dict(contract="vrai.b0-source/1", input="a" * 64, model="m",
                                              result=dict(kind="closure", entries=2)))
REF = dict(status="certified", wall_s=1.0, peak_bytes=2, claim=dict(input="a" * 64, model="m",
                                                                    result=dict(kind="closure", entries=2)))


class Pairing(unittest.TestCase):
    def test_agreement(self) -> None:
        row = pair(REPORT, 0, REF, 1.0, 2, 3)
        self.assertIsNone(row["disagreement"])
        self.assertEqual((row["source_verdict"], row["legacy_verdict"]), ("certified", "certified"))

    def test_result_difference_is_a_disagreement(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["result"]["entries"] = 3
        self.assertEqual(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"], "result differs")

    def test_verdict_kind_difference(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["result"] = dict(kind="invariant", name="x", slot=1, occurrence=0, traceStates=2)
        row = pair(REPORT, 0, ref, 1.0, 2, 3)
        self.assertEqual(row["legacy_verdict"], "certified_violation")
        self.assertEqual(row["disagreement"], "result differs")

    def test_missing_or_failed_reference_is_never_agreement(self) -> None:
        self.assertIn("missing", pair(REPORT, 0, None, 1.0, 2, 3)["disagreement"])
        self.assertIn("failed", pair(REPORT, 0, dict(status="failed"), 1.0, 2, 3)["disagreement"])

    def test_packet_identity_difference(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["input"] = "b" * 64
        self.assertEqual(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"], "packet identity differs")

    def test_demoted_verdict_with_intact_claim_is_not_agreement(self) -> None:
        report = copy.deepcopy(REPORT)
        report["verdict"] = "evidence_failure"
        self.assertIn("not a certified verdict", pair(report, 0, REF, 1.0, 2, 3)["disagreement"])

    def test_verdict_contradicting_its_own_claim(self) -> None:
        report = copy.deepcopy(REPORT)
        report["verdict"] = "certified_violation"
        self.assertIsNotNone(pair(report, 1, REF, 1.0, 2, 3)["disagreement"])

    def test_strict_exit_must_match_the_verdict(self) -> None:
        self.assertIn("strict exit", pair(REPORT, 1, REF, 1.0, 2, 3)["disagreement"])

    def test_engine_exit_must_match_the_verdict(self) -> None:
        report = copy.deepcopy(REPORT)
        report["engine"] = dict(exit=12)
        self.assertIn("engine exit", pair(report, 0, REF, 1.0, 2, 3)["disagreement"])
        del report["engine"]
        self.assertIn("engine exit", pair(report, 0, REF, 1.0, 2, 3)["disagreement"])

    def test_recording_contract_is_not_a_source_pair(self) -> None:
        report = copy.deepcopy(REPORT)
        report["claim"]["contract"] = "vrai.recording/1"
        self.assertIn("contract", pair(report, 0, REF, 1.0, 2, 3)["disagreement"])


def control(model: str, verdict: str, strict: int, engine: int, kind: str, contract: str) -> dict:
    claim = dict(contract=contract, input="a" * 64, model=model, result=dict(kind=kind, name="x", slot=1, occurrence=0, traceStates=2))
    report = dict(verdict=verdict, exit=strict, engine=dict(exit=engine), claim=claim)
    ref = dict(status="certified", wall_s=1.0, peak_bytes=2, claim=dict(input="a" * 64, model=model, result=claim["result"]))
    return dict(model=model, strict_exit=strict, wall_s=1.0, peak_bytes=2, receipt_bytes=3, report=report, reference=ref)


def good_controls() -> list[dict]:
    return [control("b0_safe", "certified", 0, 0, "closure", "vrai.b0-source/1"),
            control("b0_bad", "certified_violation", 1, 12, "invariant", "vrai.b0-source/1"),
            control("continuation_free", "certified", 0, 0, "closure", "vrai.recording/1")]


class Controls(unittest.TestCase):
    def test_expected_controls_verify(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        self.assertEqual(verify(rows), [])

    def test_empty_control_list_is_not_a_pass(self) -> None:
        self.assertTrue(verify([]))

    def test_missing_or_duplicated_control_is_not_a_pass(self) -> None:
        rows = good_controls()
        self.assertTrue(verify(rows[:2]))
        self.assertTrue(verify(rows + rows[:1]))

    def test_wrong_engine_exit_fails_even_when_strict_exit_matches(self) -> None:
        rows = good_controls()
        rows[1]["report"]["engine"]["exit"] = 0
        self.assertTrue(any("engine_exit" in p for p in verify(rows)))

    def test_demoted_verdict_fails(self) -> None:
        rows = good_controls()
        rows[0]["report"]["verdict"] = "evidence_failure"
        self.assertTrue(any("verdict" in p for p in verify(rows)))

    def test_stored_as_expected_flag_is_not_trusted(self) -> None:
        rows = good_controls()
        rows[0]["as_expected"] = True
        rows[0]["pair"] = dict(disagreement=None)
        rows[0]["strict_exit"] = 5
        self.assertTrue(verify(rows))

    def test_paired_result_is_recomputed(self) -> None:
        rows = good_controls()
        rows[1]["reference"]["claim"]["result"] = dict(kind="closure", entries=2)
        self.assertTrue(any("pair" in p for p in verify(rows)))
        rows[1]["reference"] = None
        self.assertTrue(any("pair" in p for p in verify(rows)))


class ControlReport(unittest.TestCase):
    def run_report(self, rows: list[dict]) -> int:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "controls.json"
            path.write_text(json.dumps(rows))
            with contextlib.redirect_stdout(io.StringIO()):
                return compare.controls(path, Path(d) / "out")

    def test_empty_control_list_exits_nonzero(self) -> None:
        self.assertEqual(self.run_report([]), 1)

    def test_complete_expected_controls_exit_zero(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        for r in rows:
            r["contract"] = r["report"]["claim"]["contract"]
        self.assertEqual(self.run_report(rows), 0)


if __name__ == "__main__":
    unittest.main()

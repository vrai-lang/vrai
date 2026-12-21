"""Controls for the pairing logic: it must accept agreement and name each kind of disagreement."""
import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import compare
import controls_run
from pairing import pair, verify

RUN = "r" * 64
REPORT = dict(verdict="certified", exit=0, engine=dict(exit=0), invocation=RUN, order=dict(packet_sha256="a" * 64),
              claim=dict(schema="vrai.rust-search-claim/2", contract="vrai.b0-source/1", input="a" * 64, model="m",
                         run=RUN, result=dict(kind="closure", entries=2)))
REF = dict(status="certified", exit=0, wall_s=1.0, peak_bytes=2,
           claim=dict(schema="vrai.rust-search-claim/1", input="a" * 64, model="m", run=RUN,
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

    def test_certified_status_with_a_failing_exit_is_not_agreement(self) -> None:
        for exit_ in (150, None):
            ref = copy.deepcopy(REF)
            ref["exit"] = exit_
            if exit_ is None:
                del ref["exit"]
            self.assertIn("legacy reference", pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"] or "", exit_)

    def test_source_claim_substituted_for_the_legacy_claim_is_not_agreement(self) -> None:
        ref = dict(REF, claim=copy.deepcopy(REPORT["claim"]))
        self.assertIsNotNone(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"])

    def test_legacy_claim_with_another_invocation_is_not_agreement(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["run"] = "s" * 64
        self.assertIsNotNone(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"])

    def test_source_claim_must_carry_the_report_invocation(self) -> None:
        report = copy.deepcopy(REPORT)
        report["invocation"] = "s" * 64
        self.assertIsNotNone(pair(report, 0, REF, 1.0, 2, 3)["disagreement"])

    def test_packet_identity_must_be_a_digest_bound_to_the_order(self) -> None:
        report = copy.deepcopy(REPORT)
        report["order"]["packet_sha256"] = "b" * 64
        self.assertIsNotNone(pair(report, 0, REF, 1.0, 2, 3)["disagreement"])
        report, ref = copy.deepcopy(REPORT), copy.deepcopy(REF)
        report["claim"]["input"] = ref["claim"]["input"] = report["order"]["packet_sha256"] = "not-a-digest"
        self.assertIsNotNone(pair(report, 0, ref, 1.0, 2, 3)["disagreement"])

    def test_exits_must_be_integers(self) -> None:
        for where in ("strict", "report", "engine", "reference"):
            report, ref, strict = copy.deepcopy(REPORT), copy.deepcopy(REF), 0
            if where == "strict":
                strict = False
            elif where == "report":
                report["exit"] = 0.0
            elif where == "engine":
                report["engine"]["exit"] = False
            else:
                ref["exit"] = False
            self.assertIsNotNone(pair(report, strict, ref, 1.0, 2, 3)["disagreement"], where)

    def test_numeric_type_differences_in_the_result_are_disagreements(self) -> None:
        source = control("b0_bad", "certified_violation", 1, 12, "invariant", "vrai.b0-source/1")
        for field, value in (("slot", 1.0), ("occurrence", False), ("traceStates", 2.0)):
            with self.subTest(field=field, value=value):
                ref = copy.deepcopy(source["reference"])
                ref["claim"]["result"][field] = value
                self.assertIsNotNone(pair(source["report"], 1, ref, 1.0, 2, 3)["disagreement"])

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
    claim = dict(schema="vrai.rust-search-claim/2", contract=contract, input="a" * 64, model=model, run=RUN,
                 result=dict(kind=kind, name="x", slot=1, occurrence=0, traceStates=2))
    report = dict(verdict=verdict, exit=strict, engine=dict(exit=engine), invocation=RUN, order=dict(packet_sha256="a" * 64),
                  claim=claim)
    ref = dict(status="certified", exit=0, wall_s=1.0, peak_bytes=2,
               claim=dict(schema="vrai.rust-search-claim/1", input="a" * 64, model=model, run=RUN, result=claim["result"]))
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

    def test_reference_exit_is_checked_from_evidence(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        rows[0]["reference"]["exit"] = 150
        self.assertTrue(any("b0_safe pair" in p for p in verify(rows)))

    def test_continuation_free_claim_must_match_its_verdict(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        rows[2]["report"]["claim"]["result"] = dict(kind="invariant", name="x", slot=1, occurrence=0, traceStates=2)
        self.assertTrue(any(p.startswith("continuation_free") for p in verify(rows)))

    def test_substituted_source_claims_fail_both_controls(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        for r in rows[:2]:
            r["reference"]["claim"] = copy.deepcopy(r["report"]["claim"])
        problems = verify(rows)
        self.assertTrue(any(p.startswith("b0_safe pair") for p in problems), problems)
        self.assertTrue(any(p.startswith("b0_bad pair") for p in problems), problems)

    def test_recording_control_receipt_is_validated(self) -> None:
        def bad(change):
            rows = good_controls()
            rows[2]["reference"] = None
            change(rows[2]["report"])
            return [p for p in verify(rows) if p.startswith("continuation_free")]
        cases = dict(
            engine_exit_false=lambda r: r["engine"].update(exit=False),
            report_exit_float=lambda r: r.update(exit=0.0),
            claim_schema_v1=lambda r: r["claim"].update(schema="vrai.rust-search-claim/1"),
            other_invocation=lambda r: r.update(invocation="s" * 64),
            unbound_packet=lambda r: r["order"].update(packet_sha256="b" * 64),
            malformed_packet=lambda r: (r["claim"].update(input="xyz"), r["order"].update(packet_sha256="xyz")))
        for name, change in cases.items():
            with self.subTest(name):
                self.assertTrue(bad(change))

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

    def test_rendered_pair_is_recomputed_from_evidence(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        for r in rows:
            r["contract"] = r["report"]["claim"]["contract"]
            r["pair"] = dict(legacy_verdict=r["report"]["verdict"], disagreement=None)
        rows[1]["reference"]["claim"]["result"] = dict(kind="closure", entries=2)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "controls.json"
            path.write_text(json.dumps(rows))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(compare.controls(path, Path(d) / "out"), 1)
            line = next(l for l in (Path(d) / "out/controls.md").read_text().splitlines() if l.startswith("| b0_bad "))
        self.assertIn("| certified | ", line)
        self.assertIn("result differs", line)

    def test_complete_expected_controls_exit_zero(self) -> None:
        rows = good_controls()
        rows[2]["reference"] = None
        for r in rows:
            r["contract"] = r["report"]["claim"]["contract"]
        self.assertEqual(self.run_report(rows), 0)


class ControlsRun(unittest.TestCase):
    """controls_run.main, with doubles only for the child processes it starts."""

    def run_main(self, legacy_result: dict) -> tuple[int, list[dict]]:
        expected = {m: control(m, *args) for m, *args in (
            ("b0_safe", "certified", 0, 0, "closure", "vrai.b0-source/1"),
            ("b0_bad", "certified_violation", 1, 12, "invariant", "vrai.b0-source/1"),
            ("continuation_free", "certified", 0, 0, "closure", "vrai.recording/1"))}

        def child(cmd, cwd=None, stdout=None, stderr=None, env=None, watch=None):
            if cmd[0].endswith("spock"):
                model = cmd[cmd.index("--model") + 1]
                digest = {"b0_safe": "a", "b0_bad": "b"}.get(model, "c") * 64
                report = copy.deepcopy(expected[model]["report"])
                report["claim"]["input"] = digest
                report["order"] = dict(packet_sha256=digest)
                stdout.write(json.dumps(report).encode())
                stdout.close()
                return expected[model]["strict_exit"], 1.0, 2, {digest: b"{}"}
            stdout.write(b"certified\n")
            stdout.close()
            model = "b0_safe" if cwd.name.startswith("a") else "b0_bad"
            result = legacy_result if model == "b0_bad" else expected[model]["report"]["claim"]["result"]
            (cwd / "claim.json").write_text(json.dumps(dict(schema="vrai.rust-search-claim/1", input=cwd.name, model=model,
                                                            run=RUN, result=result)))
            return 0, 1.0, 2, {}

        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "checker").mkdir()
            (root / "checker/manifest.json").write_text(json.dumps(dict(python="python3")))
            with mock.patch.object(controls_run, "timed", child), contextlib.redirect_stdout(io.StringIO()):
                code = controls_run.main(root, root / "fixtures", root / "round", root / "checker")
            return code, json.loads((root / "round/controls.json").read_text())

    def test_agreeing_pairs_pass_the_run(self) -> None:
        code, rows = self.run_main(control("b0_bad", "certified_violation", 1, 12, "invariant", "")["report"]["claim"]["result"])
        self.assertEqual((code, [r["as_expected"] for r in rows]), (0, [True, True, True]))

    def test_disagreeing_pair_fails_the_run(self) -> None:
        code, rows = self.run_main(dict(kind="closure", entries=2))
        self.assertEqual(code, 1)
        self.assertFalse(next(r for r in rows if r["model"] == "b0_bad")["as_expected"])


if __name__ == "__main__":
    unittest.main()

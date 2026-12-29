"""Exercise the trace runner with raw probe responses in place of the binaries."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

import trace_controls
from test_decl_evidence import captures, result

REVISION = "ab" * 20
TOOLS = {tool: f"{i:064x}" for i, tool in enumerate([trace_controls.BIN, *trace_controls.DUMPS, "lean"], 1)}


class TraceControls(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = captures()
        self.probed = []

    def probe(self, entry: str, model: str, log: Path) -> dict:
        self.probed.append(model)
        if model in trace_controls.REFUSALS:
            reason = trace_controls.REFUSALS[model]
            refusal = dict(status="unverified", scope={}, reason="engine refused: " + reason)
            stock = dict(model=model, outcome=dict(kind="error", message=reason))
            return dict(lower=[reason, reason], ordinary=[150, stock, ""],
                        experimental=[15, dict(model=model, result=refusal), ""])
        case = self.cases[model]
        code, stock = case["stock"]
        answer = case["answer"]
        _, _, source, _, name = case["command"]
        self.assertEqual((entry, model), (trace_controls.ENTRY, name))
        ordinary = dict(stock, spec=source, model=name, distinct=2, expectation_matched=code == 0)
        attempts = [dict(a, audit=dict(processes=a["audit"]), replay=dict(processes=a["replay"]))
                    for a in case["attempts"]]
        return dict(entry=source, model=name, lower=case["lowered"], attempts=attempts,
                    ordinary=[code, ordinary, ""], experimental=[*answer, ""])

    def rows(self):
        with patch.object(trace_controls, "probe", self.probe), redirect_stdout(StringIO()):
            return trace_controls.declaration_rows(trace_controls.declaration_cases(Path("attempts.jsonl")))

    def run_controls(self, *, failure: str | None = None, revision: str | None = REVISION) -> str:
        self.stdout = StringIO()
        digest = trace_controls.digest
        with (patch.dict(os.environ), patch.object(trace_controls, "probe", self.probe),
              patch.object(trace_controls, "Exercise") as exercise,
              patch.object(trace_controls.check, "writer"),
              patch.object(trace_controls, "digest", lambda p: TOOLS[str(p)] if str(p) in TOOLS else digest(p)),
              patch.object(trace_controls, "stale") as stale,
              redirect_stdout(self.stdout), redirect_stderr(StringIO())):
            if revision is None:
                os.environ.pop("TRACE_CONTROLS_JSON", None)
            else:
                os.environ["TRACE_CONTROLS_JSON"] = revision
            exercise.return_value.lean = Path("lean")
            refusal = dict(status="unverified", reason=trace_controls.CONSENT_REQUIRED)
            exercise.return_value.finite.side_effect = [refusal] * 11 + [
                ValueError("last refusal") if failure == "refusal" else refusal]
            stale.side_effect = [None, None, ValueError("last stale") if failure == "stale" else None]
            trace_controls.main(Path("."))
        return self.stdout.getvalue()

    def test_export_keeps_every_case_and_attempt_in_one_run(self) -> None:
        attempts = self.cases["log_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], status="unverified", reason="timeout", audit=0, replay=0))
        text = self.run_controls()
        self.assertEqual(len(text.splitlines()), 1)
        packet = json.loads(text)
        self.assertEqual(packet["cases"], self.cases)
        self.assertEqual(self.probed, [*self.cases, *trace_controls.REFUSALS])
        self.assertEqual(packet["revision"], REVISION)
        self.assertEqual(packet["tools"], TOOLS)
        self.assertEqual(packet["flags"], ["--experimental-source-certificate", "--experimental-allow-projection"])
        self.assertEqual(packet["ordinary"], ["--json", "--no-cache"])
        self.assertEqual({k: len(v["requests"]) for k, v in packet["groups"].items()},
                         dict(hidden=2, inputs=5, environment=7, log=4))
        for group in packet["groups"].values():
            self.assertEqual(group["evidence"], "declaration only")
        self.assertRegex(packet["run"], "^[0-9a-f]{32}$")
        self.assertNotEqual(json.loads(self.run_controls())["run"], packet["run"])

    def test_export_withholds_stdout_until_last_refusal_and_stale_audit(self) -> None:
        for failure in ("refusal", "stale"):
            with self.subTest(failure=failure):
                with self.assertRaisesRegex(ValueError, "last " + failure):
                    self.run_controls(failure=failure)
                self.assertEqual(self.stdout.getvalue(), "")

    def test_default_keeps_text_summary(self) -> None:
        self.assertIn("passed 8 safety pairs, 2 ordered lists, 12 refusals, 3 stale packets",
                      self.run_controls(revision=None))

    def test_saved_packet_rejects_missing_or_altered_declarations(self) -> None:
        text = self.run_controls()
        errors = dict(missing="malformed declaration", owners="wrong safety answer", decoder="wrong safety answer",
                      verdict="multiple verdicts", history="malformed attempt", receipt="wrong safety answer",
                      groups="wrong declaration groups")
        for edit, error in errors.items():
            with self.subTest(edit=edit):
                packet = json.loads(text)
                cases = packet["cases"]
                answer = result(cases["decoder_swap"])
                if edit == "missing":
                    del cases["inputs_none_bad"]
                elif edit == "owners":
                    for record in (answer, answer["receipt"]):
                        record["trace"]["owners"].reverse()
                elif edit == "decoder":
                    for record in (answer, answer["receipt"]):
                        record["trace"]["log"] = result(cases["log_ok"])["trace"]["log"]
                elif edit == "verdict":
                    attempts = cases["inputs_ok"]["attempts"]
                    attempts.insert(0, dict(attempts[0], status="refuted", route="spans"))
                elif edit == "history":
                    attempts = cases["inputs_ok"]["attempts"]
                    attempts.insert(0, dict(attempts[0], status="unverified", reason="timeout"))
                    del attempts[0]["replay"]
                elif edit == "receipt":
                    answer["receipt"]["request"] = "fe" * 32
                else:
                    packet["groups"]["log"]["evidence"] = "execution"
                with self.assertRaisesRegex(ValueError, error):
                    trace_controls.validate_packet(json.dumps(packet), REVISION, TOOLS)

    def test_export_requires_matching_provenance(self) -> None:
        text = self.run_controls()
        for key, value in (("revision", "cd" * 20), ("run", ""), ("flags", []),
                           ("tools", TOOLS | {"lean": "ff" * 32})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                trace_controls.validate_packet(json.dumps(json.loads(text) | {key: value}), REVISION, TOOLS)
        with self.assertRaisesRegex(ValueError, "full commit"):
            self.run_controls(revision="main")
        self.assertEqual(self.stdout.getvalue(), "")

    def test_optimized_export_stops_before_collection(self) -> None:
        env = dict(os.environ, TRACE_CONTROLS_JSON=REVISION)
        for flags, settings in [(["-OO"], env), ([], dict(env, PYTHONOPTIMIZE="2"))]:
            with self.subTest(flags=flags):
                proc = subprocess.run([sys.executable, "-B", *flags, trace_controls.__file__],
                                      env=settings, text=True, capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("corpus checks require assertions", proc.stderr)
                self.assertEqual(proc.stdout, "")

    def test_one_probe_per_model_and_four_declaration_rows(self) -> None:
        attempts = self.cases["log_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], status="unverified", reason="timeout", audit=0, replay=0))
        rows = self.rows()
        self.assertEqual(self.probed, list(self.cases))
        self.assertEqual([r.setting for r in rows],
                         ["setting.hidden", "setting.inputs", "setting.environment", "setting.log"])
        self.assertEqual([r.evidence for r in rows], ["declaration only"] * 4)
        self.assertEqual(dict(pair for r in rows for pair in r.requests),
                         {name: case["attempts"][-1]["request"] for name, case in self.cases.items()})

    def test_distinct_models_cannot_share_a_valid_request(self) -> None:
        request = result(self.cases["log_ok"])["receipt"]["request"]
        case = self.cases["decoder_swap"]
        case["attempts"][0]["request"] = result(case)["receipt"]["request"] = request
        with self.assertRaisesRegex(ValueError, "reused request"):
            self.rows()

    def test_wrong_source_cannot_be_relabelled_as_the_fixture(self) -> None:
        self.cases["hidden_ok"]["command"][2] = "ci/language_pairs/last/trace.spock"
        with self.assertRaisesRegex(ValueError, "wrong source"):
            self.rows()

    def test_final_attempt_must_carry_the_safety_route(self) -> None:
        self.cases["inputs_bad"]["attempts"][0]["route"] = "proposed"
        with self.assertRaisesRegex(ValueError, "wrong safety attempt"):
            self.rows()

    def test_earlier_attempt_for_another_request_is_not_discarded(self) -> None:
        attempts = self.cases["inputs_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], request="ab" * 32, status="unverified", reason="timeout"))
        with self.assertRaisesRegex(ValueError, "request"):
            self.rows()

    def test_ordinary_failing_step_must_still_be_send(self) -> None:
        self.cases["inputs_bad"]["stock"][1]["trace"][1]["action"] = "State::reset"
        with self.assertRaisesRegex(ValueError, "wrong failing action"):
            self.rows()

    def reject_binding(self, model: str, trace: dict) -> None:
        answer = result(self.cases[model])
        answer["trace"] = trace
        answer["receipt"]["trace"] = deepcopy(trace)
        with self.assertRaisesRegex(ValueError, "wrong safety answer or declaration"):
            self.rows()

    def test_valid_decoder_swap_with_safety_unchanged(self) -> None:
        self.reject_binding("decoder_violation", result(self.cases["log_bad"])["trace"])

    def test_absent_environment_cannot_replace_empty_even_with_matching_owners(self) -> None:
        self.reject_binding("environment_none", result(self.cases["environment_default"])["trace"])

    def test_reordered_inputs_with_unchanged_owners(self) -> None:
        trace = deepcopy(result(self.cases["ordered_inputs"])["trace"])
        trace["inputs"]["names"].reverse()
        self.reject_binding("ordered_inputs", trace)


if __name__ == "__main__":
    unittest.main()

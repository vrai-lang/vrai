"""Locked pilot and synthetic artifact controls. No measurement or promotion."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import compare
import history
from cases import CASES, HERE
from inventory import inventory
from run import digest
from test_decl_evidence import capture, result
from validate import ALL, evaluate, read_evidence, snapshot, snapshot_cases


SHA = "a" * 40
RUNNER = "12345"
HIDDEN = "setting.hidden"


def synthetic_hidden() -> list[dict]:
    trace = dict(evidence="declaration only", hidden=dict(position=4, names=["send"]),
                 inputs=None, environment=None, log=None,
                 owners=[["State::send", "environment"], ["State::reset", "test"], ["State::line", "test"]])
    pair = []
    for index, (entry, model) in enumerate(ALL[HIDDEN]):
        case = capture(model, index == 1, trace)
        # The synthetic builder defaults to trace_controls.spock. The matrix
        # exercises the distinct entry trace.spock, with the same send witness.
        case["command"][2] = entry
        case["files"] = {entry: digest(entry)}
        pair.append(case)
    return pair


class ScopeDelta(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = inventory()
        cls.prior = history.previous()
        cls.pilot = read_evidence()
        cls.outcomes = evaluate(cls.pilot)

    def test_locked_pilot_has_no_trace_measurement(self):
        report = compare.breakdown(self.catalog, self.pilot["cases"], self.outcomes, self.prior)
        self.assertEqual(report["raw_comparison"]["transitions"], {})
        self.assertEqual(report["rows"][HIDDEN]["raw"], "untested")
        self.assertEqual(report["rows"][HIDDEN]["pair"], [])
        self.assertEqual(report["groups"]["Core"]["semantic_checked"], 3)
        retry = report["rows"]["chance.retry"]
        self.assertEqual(retry["raw"], "partial")
        self.assertIn("expect@4", retry["reason"])
        self.assertEqual(retry["pair"][1]["scope"]["omitted"], [["expect", 4]])
        self.assertFalse(retry["semantic_checked"])

    def test_same_command_can_serve_multiple_catalog_ids(self):
        pair = self.pilot["cases"]["chance.retry"]
        compare.check_requests({"first": pair, "second": deepcopy(pair)})

    def test_historical_snapshot_does_not_lose_an_unmeasured_hidden_pair(self):
        data = snapshot()
        outcomes = evaluate(data, data["revision"], snapshot_cases(data))
        report = compare.breakdown(self.catalog, data["cases"], outcomes, self.prior)
        self.assertEqual(report["rows"][HIDDEN]["raw"], "untested")
        for group, checked in (("Core", 360), ("Combinations", 4), ("Extensions", 1)):
            self.assertEqual(report["groups"][group]["raw"]["checked"], checked)
            self.assertEqual(report["groups"][group]["semantic_checked"], checked)
        self.assertEqual(report["areas"]["Settings"]["semantic_checked"], 9)

    def test_hidden_loss_survives_scope_split(self):
        # A hypothetical future pair outcome, never a valid current candidate.
        prior = dict(self.prior, statuses=self.prior["statuses"] | {HIDDEN: "checked"})
        cases = {HIDDEN: synthetic_hidden()}
        for status in ("checked", "partial", "resource", "unknown", "unsupported"):
            with self.subTest(status=status):
                outcomes = {HIDDEN: (status, "synthetic reason")}
                report = compare.breakdown(self.catalog, cases, outcomes, prior)
                changes = report["raw_comparison"]
                self.assertEqual(HIDDEN in changes["regressions"], status != "checked")
                if status != "checked":
                    self.assertEqual(changes["transitions"][HIDDEN], f"checked → {status}")
                self.assertEqual(report["rows"][HIDDEN]["reason"], "synthetic reason")
                self.assertEqual(report["areas"]["Settings"]["semantic_checked"], 0)

    def test_optimized_validator_stops_before_output(self):
        proc = subprocess.run([sys.executable, "-B", "-OO", compare.__file__, ".", SHA, RUNNER],
                              capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("require assertions", proc.stderr)
        self.assertEqual(proc.stdout, "")


class Artifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Only the consumer's notion of a complete registry is miniaturized.
        # The real evaluator, candidate controls and history read these pairs.
        cls.registry = CASES | {HIDDEN: ALL[HIDDEN]}
        cls.data = read_evidence()
        inputs = ("cases.py", "run.py", "expansion.py", "catalog.tsv", "sources.sha256", "justfile")
        cls.data.update(revision=SHA, run="b" * 32, harness={k: digest(HERE / k) for k in inputs},
                        measurement=dict(runner=RUNNER, wall_seconds=1, peak_child_kib=128))
        cls.data["cases"][HIDDEN] = synthetic_hidden()
        results = evaluate(cls.data, SHA, list(cls.registry))
        prior = history.previous()
        changes = history.comparison(prior["statuses"], history.catalog_statuses(inventory(), results))
        cls.summary = dict(revision=SHA, run=cls.data["run"], diagnostic=True, full=True,
                           selected=list(cls.registry), results=results, comparison=changes,
                           cost=dict(cls.data["measurement"], job_seconds=2, runner_minutes=1),
                           reviewed_reference=prior["review"])

    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.raw = self.folder / "raw.json"
        self.sidecar = self.folder / "summary.json"
        self.meta = deepcopy(self.summary)
        self.write_artifact(self.data)
        self.enterContext(patch.object(compare, "ALL", self.registry))

    def write_artifact(self, data):
        self.raw.write_text(json.dumps(data))
        self.meta["sha256"] = digest(self.raw)
        self.sidecar.write_text(json.dumps(self.meta))

    def test_full_synthetic_artifact(self):
        report = compare.compare(self.folder, SHA, RUNNER)
        self.assertTrue(report["diagnostic"])
        self.assertEqual({k: v["catalogued"] for k, v in report["groups"].items()},
                         {"Core": 434, "Extensions": 8, "Combinations": 13})
        settings = report["areas"]["Settings"]
        self.assertEqual(settings["catalogued"], 37)
        self.assertEqual(settings["raw"], dict(checked=1, unsupported=1, partial=0,
                                                resource=0, unknown=0, untested=35))
        self.assertEqual(settings["semantic_checked"], 0)
        core = report["groups"]["Core"]
        self.assertEqual(core["raw"]["checked"], 4)
        self.assertEqual(core["semantic_checked"], 3)
        self.assertEqual(core["semantic_by_engine"], {"induction / finite": 2, "finite / finite": 1})
        self.assertEqual(report["rows"]["chance.retry"]["raw"], "partial")
        refusal = report["rows"]["constraint.edge"]["pair"][1]
        self.assertEqual(refusal["verdict"], "unverified")
        self.assertIsNone(refusal["request"])
        self.assertEqual(report["raw_comparison"]["transitions"][HIDDEN], "untested → checked")
        hidden = report["rows"][HIDDEN]
        self.assertEqual(hidden["duty"], "declaration")
        self.assertEqual(hidden["pair"][1]["verdict"], "refuted")
        self.assertFalse(hidden["semantic_checked"])
        self.assertNotIn("setting.expect", report["rows"])
        self.assertNotIn("expect.assumption", report["rows"])
        for name, size in (("declaration", 4), ("projected_ranking", 1), ("grade", 6)):
            column = report["auxiliary"][name]
            self.assertEqual(column["evidence"], "unavailable")
            self.assertEqual(len(column["ids"]), size)
        print("Synthetic only", json.dumps(dict(Core=core, Settings=settings, auxiliary=report["auxiliary"])))

    def test_external_pins_override_matching_files(self):
        for revision, runner, error in (("c" * 40, RUNNER, "revision"), (SHA, "987", "runner")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                compare.compare(self.folder, revision, runner)

    def test_partial_labelled_full_against_real_registry(self):
        with patch.object(compare, "ALL", ALL), self.assertRaisesRegex(ValueError, "full diagnostic"):
            compare.compare(self.folder, SHA, RUNNER)

    def test_inconsistent_summary(self):
        keys = self.meta["selected"]
        for field, value, error in [
            ("full", 1, "full diagnostic"), ("selected", keys[:-1], "full diagnostic"),
            ("selected", keys + [HIDDEN], "full diagnostic"), ("revision", "d" * 40, "revision"),
            ("cost", dict(self.meta["cost"], runner="234"), "runner"),
            ("cost", dict(self.meta["cost"], wall_seconds=True), "measurement"),
            ("sha256", "0" * 64, "digest"), ("run", "0" * 32, "mismatched run"),
            ("results", {}, "inconsistent results"), ("comparison", {}, "inconsistent history"),
        ]:
            self.sidecar.write_text(json.dumps(self.meta | {field: value}))
            with self.subTest(field=field, error=error), self.assertRaisesRegex(ValueError, error):
                compare.compare(self.folder, SHA, RUNNER)

    def test_rehashed_bad_raw(self):
        for error in ("full diagnostic", "stale harness", "wrong command", "missing hidden action"):
            data = deepcopy(self.data)
            if error == "full diagnostic":
                del data["cases"][HIDDEN]
            elif error == "stale harness":
                data["harness"]["run.py"] = "0" * 64
            elif error == "wrong command":
                data["cases"]["option.present"][0]["command"][-1] = "absent"
            else:
                data["cases"][HIDDEN][1]["stock"][1]["trace"][1]["action"] = "State::reset"
            self.write_artifact(data)
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                compare.compare(self.folder, SHA, RUNNER)

    def test_rehashed_requests_with_matching_attempts(self):
        cases = self.data["cases"]
        option = result(cases["option.present"][0])["receipt"]["request"]
        branch = result(cases["branch.recover"][0])["receipt"]["request"]
        for key, request, error in (
            ("option.present", option, "reused request"),
            ("step.change", option, "reused request"),
            ("branch.recover", branch, "reused request"),  # Same model name, different entries.
            ("option.present", "0" * 64, "empty request"),
        ):
            with self.subTest(key=key, error=error):
                data = deepcopy(self.data)
                negative = data["cases"][key][1]
                answer = result(negative)
                answer["receipt"]["request"] = request
                if "branching" in answer:
                    answer["branching"]["request"] = request
                for attempt in negative["attempts"]:
                    attempt["request"] = request
                self.assertEqual(evaluate(data, SHA, list(self.registry)), self.summary["results"])
                self.write_artifact(data)
                with self.assertRaisesRegex(ValueError, error):
                    compare.compare(self.folder, SHA, RUNNER)

    def test_duplicate_keys_in_either_file(self):
        for path in (self.sidecar, self.raw):
            original = path.read_text()
            path.write_text(original.replace('"runner":', '"runner":"12345","runner":', 1))
            with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, "duplicate evidence key"):
                compare.compare(self.folder, SHA, RUNNER)
            path.write_text(original)

    def test_summary_alone_is_never_evidence(self):
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "summary.json").write_bytes(self.sidecar.read_bytes())
            with self.assertRaises(FileNotFoundError):
                compare.compare(Path(folder), SHA, RUNNER)


if __name__ == "__main__":
    unittest.main()

"""Tool-free tests of the strict certified-run scorer, against real output of the installed CLI.

The fixtures under fixtures/strict/real are what the installed `spock` printed for the three
cases and two damaged copies of its installation (`just capture-strict`). `strict_controls.py`
removes each `# guard:` check of strict.py in turn and requires its `test_guard_*` test to go red.
"""

import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

import inventory
from rows import Outcome, RunPath, Status, Verdict, read_rows
import run
import strict

REAL = Path(__file__).resolve().parent / "fixtures/strict/real"
ENTRY, MODEL = "specs/lost_update.spock", "one_proc"
REQ = ("invariants[0]:State::no_lost_update",)
UNRUN = {REQ[0]: Status.NOT_CHECKED}


def fixture(name: str) -> tuple[dict, int]:
    return json.loads((REAL / f"{name}.json").read_text()), int((REAL / f"{name}.exit").read_text())


PINS = {"spock": "e5a2f5ab4f23cd8824794e0572e3ed7768ede9d54e1cf9f3fde24ddab4ec740b",
        "exporter": "1e735eaf4bc487f4d820fe39cef5e7e5517388cf5f840cb32889e371dbafde1e",
        "checker": "e10aa6651f416da8a00b770481ec677be3fcef02e75f34cb13fc0c970dad9e1a"}


def score(data: dict, code: int, requests=REQ, entry=ENTRY, model=MODEL, timed_out=False, pins=PINS,
          flavor="b3") -> strict.Strict:
    return strict.score_strict(requests, entry, model, code, timed_out, json.dumps(data).encode(), 3600, pins, flavor)


def edited(name: str, change) -> tuple[dict, int]:
    data, code = fixture(name)
    data = copy.deepcopy(data)
    change(data)
    return data, code


class RealRuns(unittest.TestCase):
    def test_a_certified_closure_is_a_safe_engine_certificate(self):
        data, code = fixture("safe")
        result = score(data, code)
        self.assertEqual((code, result.outcome, result.verdict, result.failing, result.engine_exit),
                         (0, Outcome.ENGINE_CERTIFICATE, Verdict.SAFE, None, 0))
        self.assertEqual(result.requests, {REQ[0]: Status.ESTABLISHED})

    def test_a_certified_replay_is_a_violation_of_the_request_it_names(self):
        data, code = fixture("violation")
        result = score(data, code, model="two_procs")
        self.assertEqual((code, result.outcome, result.verdict, result.failing, result.engine_exit),
                         (1, Outcome.ENGINE_CERTIFICATE, Verdict.VIOLATION, REQ[0], 12))
        self.assertEqual(result.requests, {REQ[0]: Status.REFUTED})

    def test_a_model_outside_the_certified_slice_is_refused_not_answered(self):
        data, code = fixture("refused")
        result = score(data, code, model="with_temporal")
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.UNSUPPORTED, None))
        self.assertIn("outside the explicit invariant capture slice", result.detail)
        self.assertEqual(result.requests, UNRUN)

    def test_a_checker_that_declines_a_supported_model_is_a_verifier_failure_not_a_refusal(self):
        # Sibling models of one_proc in the same file leave the checker's readiness gate with exit 1.
        # The message does not say the gate is only about scope, so the row keeps it as a failure.
        data, code = fixture("scope")
        result = score(data, code)
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.VERIFIER_FAILURE, None))
        self.assertIn("scope admission", result.detail)

    def test_a_stalled_host_guard_is_unavailable_not_a_verdict_on_the_model(self):
        data, code = fixture("hostload")
        result = score(data, code)
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.UNAVAILABLE, None))
        self.assertTrue(result.detail.startswith("host guard stalled"), result.detail)

    def test_a_model_that_does_not_load_is_a_load_failure(self):
        data, code = fixture("unloaded")
        result = score(data, code, model="unloadable")
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.LOAD_FAILURE, None))
        self.assertIn("a property is a fn to `Temporal`", result.detail)

    def test_a_tampered_checker_is_a_damaged_installation(self):
        data, code = fixture("damaged")
        result = score(data, code)
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.UNAVAILABLE, None))
        self.assertTrue(result.detail.startswith("damaged installation: "), result.detail)
        self.assertEqual(result.requests, UNRUN)

    def test_a_missing_checker_is_a_damaged_installation(self):
        data, code = fixture("missing")
        result = score(data, code)
        self.assertEqual((code, result.outcome, result.verdict), (150, Outcome.UNAVAILABLE, None))
        self.assertTrue(result.detail.startswith("damaged installation: "), result.detail)

    def test_no_failed_run_establishes_anything(self):
        for name in ("refused", "unloaded", "scope", "damaged", "missing", "hostload"):
            data, code = fixture(name)
            result = score(data, code)
            self.assertNotIn(Status.ESTABLISHED, result.requests.values(), name)
            self.assertNotEqual(result.outcome, Outcome.ENGINE_CERTIFICATE, name)

    def test_a_failed_run_printed_as_an_exit_zero_is_never_certified(self):
        for name in ("damaged", "missing", "refused", "scope"):
            data, _ = fixture(name)
            self.assertEqual(score(data, 0).outcome, Outcome.VERIFIER_FAILURE, name)

    def test_a_diagnostic_that_mentions_an_installation_fault_keeps_its_own_class(self):
        loads = edited("unloaded", lambda d: d.update(error="the model did not load: No such file or directory "
                                                      "(os error 2) while reading checker input changed"))
        self.assertEqual(score(*loads).outcome, Outcome.LOAD_FAILURE)
        rejected = edited("unloaded", lambda d: d.update(error="B1/B2 verifier Some(1): checker input changed"))
        self.assertEqual(score(*rejected).outcome, Outcome.VERIFIER_FAILURE)

    def test_the_wall_budget_is_resource_exhaustion_whatever_was_printed(self):
        data, code = fixture("safe")
        result = score(data, code, timed_out=True)
        self.assertEqual((result.outcome, result.verdict), (Outcome.RESOURCE_EXHAUSTED, None))
        self.assertEqual(result.requests, {REQ[0]: Status.OPEN})


class Shapes(unittest.TestCase):
    def test_an_installation_without_a_verifier_never_answers(self):
        capture_only = {"verdict": "incomplete", "exit": 15, "evidence": None, "invocation": "r", "files": [],
                        "engine": {"exit": 0, "report": {}}, "error": f"{strict.CAPTURE_ONLY}: source and "
                        "lowering verification unavailable"}
        result = score(capture_only, 15)
        self.assertEqual((result.outcome, result.verdict, result.engine_exit), (Outcome.UNAVAILABLE, None, 0))
        self.assertTrue(result.detail.startswith("no verifier installed"), result.detail)

    def test_an_unclassified_refusal_is_a_verifier_failure_not_a_refusal(self):
        data, code = edited("refused", lambda d: d.update(error="something else went wrong"))
        result = score(data, code)
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)
        self.assertIn("unclassified", result.detail)

    def test_a_checker_that_rejects_is_a_verifier_failure(self):
        data, code = edited("refused", lambda d: d.update(error="B1/B2 verifier Some(1): bad"))
        self.assertEqual(score(data, code).outcome, Outcome.VERIFIER_FAILURE)

    def test_the_older_proof_path_report_is_not_this_contract(self):
        data, code = edited("safe", lambda d: d.pop("claim"))
        result = score(data, code)
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)
        self.assertIn("report contract", result.detail)

    def test_garbage_and_crashes_fail_closed(self):
        for stdout, code in ((b"", 150), (b"not json", 0), (b"[]", 0), (b"{}", 0), (b'{"exit":0,"exit":0}', 0)):
            result = strict.score_strict(REQ, ENTRY, MODEL, code, False, stdout, 3600, PINS)
            self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE, stdout)
        data, _ = fixture("safe")
        for code in (None, 2, -9, 10):
            result = strict.score_strict(REQ, ENTRY, MODEL, code, False, json.dumps(data).encode(), 3600, PINS)
            self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE, code)

    def test_an_unknown_envelope_field_is_refused(self):
        data, code = edited("safe", lambda d: d.update(extra=1))
        self.assertEqual(score(data, code).outcome, Outcome.VERIFIER_FAILURE)


def legacy(data: dict) -> None:
    """The in-tree strict envelope, as no installation here prints it: B3's report without a claim, scope
    typed_model. Synthetic: no legacy installation exists on this host, so these shapes are derived
    from the real B3 ones and the in-tree consumer's source (certified_strict.rs)."""
    data.pop("claim", None)
    if data["evidence"] is not None:
        data["evidence"]["certification"]["scope"] = "typed_model"


# Each guard of strict.py: the fixture to damage, the damage, and the scoring arguments. A damaged
# fixture must be a verifier failure. With its guard removed it would be an answer.
GUARDS = {
    "answer_without_error": ("safe", lambda d: d.update(error="boom"), {}),
    "schemas": ("safe", lambda d: d["evidence"].update(schema="vrai.evidence-report/2"), {}),
    "one_invocation": ("safe", lambda d: d["claim"].update(run="another"), {}),
    "subject": ("safe", lambda d: d["claim"].update(model="other"), {}),
    "scope": ("safe", lambda d: d["evidence"]["certification"].update(scope="typed_model"), {}),
    "tool_pins": ("safe", lambda d: d["evidence"]["identity"]["tools"].update(spock="0" * 64), {}),
    "whole_model": ("safe", lambda d: d["evidence"].update(scope="subset"), {}),
    "checker_bound": ("safe", lambda d: d["evidence"]["identity"].update(certification=None), {}),
    "engine_run": ("safe", lambda d: d["evidence"]["raw"].update(cached=True), {}),
    "engine_report": ("safe", lambda d: d["engine"]["report"].update(model="other"), {}),
    "inventory": ("safe", lambda d: None, {"requests": ("invariants[0]:State::another",)}),
    "safe_report": ("safe", lambda d: d["evidence"].update(outcome="incomplete"), {}),
    "safe_claim": ("safe", lambda d: d["claim"].update(input="0" * 64), {}),
    "safe_engine": ("safe", lambda d: d["engine"]["report"].update(distinct=99), {}),
    "every_request": ("safe", lambda d: d["evidence"]["claims"][0].update(
        certified={"status": "unchecked", "why": {"reason": "stopped_at_failure"}}), {}),
    "exit_verdict": ("safe", lambda d: d.update(verdict="certified_violation"), {}),
    "violation_report": ("violation", lambda d: d["evidence"].update(outcome="complete"), {"model": "two_procs"}),
    "violation_claim": ("violation", lambda d: d["claim"]["result"].update(name="other"), {"model": "two_procs"}),
    "violation_engine": ("violation", lambda d: d["engine"]["report"]["outcome"].update(name="other"),
                         {"model": "two_procs"}),
    "refuted_request": ("violation", lambda d: d["evidence"]["claims"][0].update(certified={"status": "established"}),
                        {"model": "two_procs"}),
    "refusal_has_no_evidence": ("refused", lambda d: d.update(evidence=fixture("safe")[0]["evidence"]),
                                {"model": "with_temporal"}),
    "capture_only": ("refused", lambda d: d.update(exit=15, verdict="incomplete", error="some other reason"),
                     {"model": "with_temporal", "code": 15}),
}


def guard_test(name: str, base: str, change, kwargs: dict):
    def run(self: unittest.TestCase) -> None:
        data, code = edited(base, change)
        result = score(data, kwargs.get("code", code), **{k: v for k, v in kwargs.items() if k != "code"})
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE, f"{name} let {result.outcome} through")
        self.assertIsNone(result.verdict)
    return run


class Baseline(unittest.TestCase):
    """The harness scores a retained certified run with this contract, not the proof-only one."""

    def scored(self, fixture_name: str, key: str) -> list:
        data, code = fixture(fixture_name)
        stdout = json.dumps(data).encode()
        snapshot = Path(__file__).resolve().parent / "snapshots/current.json"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "output").mkdir()
            (out / "output/000.stdout").write_bytes(stdout)
            (out / "manifest.json").write_text(json.dumps(
                {"snapshot": "current", "inventory_sha256": inventory.load(snapshot).digest(),
                 "strict_pins": PINS}))
            attempt = dict(identity=key, path="certified_run", command=[], exit=code, timed_out=False, wall=1.5,
                           peak_bytes=7, stdout_sha256=hashlib.sha256(stdout).hexdigest(), stdout="000.stdout",
                           detail="")
            (out / "attempts.jsonl").write_text(json.dumps(attempt) + "\n")
            run.score(out, out / "rows.jsonl")
            return read_rows(out / "rows.jsonl")

    def test_a_certified_closure_is_a_certified_run_answer_row(self):
        (row,) = self.scored("safe", "specs/lost_update.spock one_proc")
        self.assertEqual((row.path, row.outcome, row.verdict), (RunPath.CERTIFIED_RUN, Outcome.ENGINE_CERTIFICATE,
                                                                 Verdict.SAFE))
        self.assertEqual(row.requests, {REQ[0]: Status.ESTABLISHED})
        self.assertEqual([(s.name, s.wall) for s in row.stages], [("certified_run_process", 1.5)])

    def test_a_damaged_installation_is_never_an_answer_row(self):
        (row,) = self.scored("damaged", "specs/lost_update.spock one_proc")
        self.assertEqual((row.outcome, row.verdict), (Outcome.UNAVAILABLE, None))

    def test_the_same_output_under_the_wrong_model_is_not_an_answer(self):
        (row,) = self.scored("safe", "specs/lost_update.spock two_procs")
        self.assertEqual((row.outcome, row.verdict), (Outcome.VERIFIER_FAILURE, None))


class Legacy(unittest.TestCase):
    def test_a_legacy_certified_closure_and_replay_are_answers(self):
        data, code = edited("safe", legacy)
        result = score(data, code, flavor="legacy")
        self.assertEqual((result.outcome, result.verdict), (Outcome.ENGINE_CERTIFICATE, Verdict.SAFE))
        data, code = edited("violation", legacy)
        result = score(data, code, model="two_procs", flavor="legacy")
        self.assertEqual((result.outcome, result.verdict, result.failing), (Outcome.ENGINE_CERTIFICATE,
                                                                             Verdict.VIOLATION, REQ[0]))

    def test_each_flavor_refuses_the_others_envelope(self):
        safe, code = edited("safe", legacy)
        self.assertEqual(score(safe, code, flavor="b3").outcome, Outcome.VERIFIER_FAILURE)
        real, code = fixture("safe")
        self.assertEqual(score(real, code, flavor="legacy").outcome, Outcome.VERIFIER_FAILURE)

    def test_legacy_refusals_score_like_b3_refusals(self):
        for name, model, outcome in (("refused", "with_temporal", Outcome.UNSUPPORTED),
                                     ("damaged", MODEL, Outcome.UNAVAILABLE)):
            data, code = fixture(name)
            self.assertEqual(score(data, code, model=model, flavor="legacy").outcome, outcome, name)

    def test_a_legacy_incomplete_report_is_a_non_answer(self):
        data, _ = edited("safe", legacy)
        data.update(verdict="incomplete", exit=15)
        data["evidence"]["certification"] = {"status": "unsupported", "reason": "expect is set", "affected": []}
        for claim in data["evidence"]["claims"]:
            claim["certified"] = {"status": "unchecked", "why": {"reason": "prerequisite_unavailable"}}
        result = score(data, 15, flavor="legacy")
        self.assertEqual((result.outcome, result.verdict), (Outcome.UNSUPPORTED, None))
        self.assertNotIn(Status.ESTABLISHED, result.requests.values())
        data["evidence"]["certification"] = {"status": "inconclusive", "obligation": "closure"}
        self.assertEqual(score(data, 15, flavor="legacy").outcome, Outcome.OPEN_OBLIGATION)

    def test_a_report_from_other_tools_is_never_an_answer(self):
        data, code = fixture("safe")
        self.assertEqual(score(data, code, pins=dict(PINS, checker="0" * 64)).outcome, Outcome.VERIFIER_FAILURE)
        self.assertEqual(score(data, code, pins=None).outcome, Outcome.VERIFIER_FAILURE)


class Guards(unittest.TestCase):
    def test_guard_host_guard(self):
        data, code = fixture("hostload")
        self.assertEqual(score(data, code).outcome, Outcome.UNAVAILABLE)

    def test_guard_damaged_install(self):
        data, code = fixture("damaged")
        self.assertEqual(score(data, code).outcome, Outcome.UNAVAILABLE)


for _name, (_base, _change, _kwargs) in GUARDS.items():
    setattr(Guards, f"test_guard_{_name}", guard_test(_name, _base, _change, _kwargs))


if __name__ == "__main__":
    unittest.main()

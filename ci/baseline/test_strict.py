"""Tool-free tests of the strict certified-run scorer, against real output of the installed CLI.

The fixtures under fixtures/strict/real are what the installed `spock` printed for the three
cases and two damaged copies of its installation (`just capture-strict`). `strict_controls.py`
removes each `# guard:` check of strict.py in turn and requires its `test_guard_*` test to go red.
"""

import copy
import hashlib
import json
from pathlib import Path
import tarfile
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
    if name == "legacy15":
        # Synthetic, like legacy(): the in-tree consumer's incomplete report, unsupported and unchecked.
        data = copy.deepcopy(fixture("safe")[0])
        legacy(data)
        data.update(verdict="incomplete", exit=15)
        data["evidence"]["certification"] = {"status": "unsupported", "reason": "expect is set", "affected": []}
        for claim in data["evidence"]["claims"]:
            claim["certified"] = {"status": "unchecked", "why": {"reason": "prerequisite_unavailable"}}
        return data, 15
    return json.loads((REAL / f"{name}.json").read_text()), int((REAL / f"{name}.exit").read_text())


PINS = {"spock": "e5a2f5ab4f23cd8824794e0572e3ed7768ede9d54e1cf9f3fde24ddab4ec740b",
        "exporter": "1e735eaf4bc487f4d820fe39cef5e7e5517388cf5f840cb32889e371dbafde1e",
        "checker": "e10aa6651f416da8a00b770481ec677be3fcef02e75f34cb13fc0c970dad9e1a"}


def score(data: dict, code: int, requests=REQ, entry=ENTRY, model=MODEL, timed_out=False, pins=PINS,
          flavor="b3", graph=None) -> strict.Strict:
    return strict.score_strict(requests, entry, model, code, timed_out, json.dumps(data).encode(), 3600,
                               pins, flavor, graph=graph)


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


class Withheld(unittest.TestCase):
    # Preserve the real engine results. Replace the old verdict with the three
    # observed exit-15 forms from strict acceptance run 50804992522.
    NESTED = "unsupported: nested action continuation (Rust and IR evaluator order, #608)"
    CLOSURE = "no reviewed deadlock-enabled closure proof for this source and model"
    REPLAY = "no reviewed deadlock-enabled replay for this installation, source and outcome"

    def envelope(self, reason, source="safe"):
        data, _ = fixture(source)
        del data["claim"]
        data.update(verdict="incomplete", exit=15, evidence=None, error=reason)
        if reason == self.NESTED:
            data["order"] = dict(status="unsupported", reason="nested_action_continuation",
                                 ir_sha256="a" * 64, packet_sha256="b" * 64)
        return data

    def test_observed_refusals_keep_the_engine_result_but_answer_no_request(self):
        for reason, source in ((self.NESTED, "safe"), (self.NESTED, "violation"),
                               (self.CLOSURE, "safe"), (self.REPLAY, "violation")):
            with self.subTest(reason=reason, source=source):
                data = self.envelope(reason, source)
                result = score(data, 15, model=data["engine"]["report"]["model"])
                self.assertEqual((result.outcome, result.verdict, result.requests, result.engine_exit),
                                 (Outcome.UNSUPPORTED, None, UNRUN, data["engine"]["exit"]))

    def rejected(self, data, **kwargs):
        result = score(data, 15, **kwargs)
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)
        self.assertTrue(result.detail.startswith("report contract,"), result.detail)

    def test_unreviewed_deadlock_is_unsupported_only_with_a_trace(self):
        data = self.envelope(self.REPLAY, "violation")
        data["engine"]["exit"] = 11
        report = data["engine"]["report"]
        report["outcome"] = {"kind": "deadlock"}
        self.assertEqual(score(data, 15, model="two_procs").outcome, Outcome.UNSUPPORTED)
        report["trace"] = []
        self.rejected(data, model="two_procs")

    def test_guard_refusal_order(self):
        for change in (dict(reason="other"), dict(status="eligible"), dict(ir_sha256="a" * 63),
                       dict(packet_sha256="z" * 64), dict(extra=None)):
            data = self.envelope(self.NESTED)
            data["order"].update(change)
            self.rejected(data)

    def test_guard_refusal_subject(self):
        data = self.envelope(self.CLOSURE)
        self.rejected(data, model="other")
        self.rejected(data, entry="other.spock")
        self.rejected(dict(data, invocation=None))
        self.rejected(dict(data, files=[]))
        data["engine"]["report"]["spec"] = "unrelated/lost_update.spock"
        self.rejected(dict(data, files=["unrelated/lost_update.spock"]))

    def test_refusal_requires_the_assigned_entry_and_imports_relative_to_spec_root(self):
        data = self.envelope(self.CLOSURE)
        entry = "example/spec/nested/lost_update.spock"
        graph = (inventory.GraphFile(entry, "lost_update", "a" * 64, ("base",)),
                 inventory.GraphFile("example/spec/base.spock", "base", "b" * 64, ()))
        data["files"] = ["base.spock", "nested/lost_update.spock"]
        data["engine"]["report"]["spec"] = "nested/lost_update.spock"
        self.assertEqual(score(data, 15, entry=entry, graph=graph).outcome, Outcome.UNSUPPORTED)
        for files in (data["files"][1:], ["other/base.spock", *data["files"][1:]], data["files"] * 2):
            self.rejected(dict(data, files=files), entry=entry, graph=graph)

    def test_guard_refusal_search(self):
        for change in (dict(distinct=0), dict(distinct=True), dict(unchecked=["State::no_lost_update"]),
                       dict(seen_set="packed"), dict(witnesses=[{}]), dict(distinct_by_depth=[1, 2])):
            data = self.envelope(self.NESTED)
            data["engine"]["report"].update(change)
            self.rejected(data)

    def test_guard_refusal_invariant(self):
        for outcome in ({"kind": "invariant"}, {"kind": "invariant", "name": "Other::no_lost_update"}):
            data = self.envelope(self.REPLAY, "violation")
            data["engine"]["report"]["outcome"] = outcome
            self.rejected(data, model="two_procs")

    def test_guard_refusal_trace(self):
        data = self.envelope(self.REPLAY, "violation")
        report = data["engine"]["report"]
        trace = report["trace"]
        for invalid in ([None], [None, *trace[1:]], trace[:-1],
                        [dict(trace[0], action="State::read"), *trace[1:]],
                        [*trace[:-1], dict(trace[-1], args=None)],
                        [*trace[:-1], dict(trace[-1], state={"other": 0})]):
            report["trace"] = invalid
            self.rejected(data, model="two_procs")

    def test_guard_refusal_engine(self):
        self.rejected(self.envelope(self.REPLAY))
        data = self.envelope(self.CLOSURE)
        self.rejected(dict(data, engine=None))
        self.rejected(dict(data, engine=dict(data["engine"], exit=False)))
        data["engine"]["report"]["outcome"] = {"kind": "deadlock"}
        self.rejected(data)

    def test_refusal_does_not_admit_a_claim_or_widen_other_envelopes(self):
        data = self.envelope(self.NESTED)
        self.rejected(data, flavor="legacy")
        self.rejected(dict(data, claim=None))
        self.rejected(dict(data, evidence={}))
        self.rejected(dict(data, error=self.CLOSURE))
        self.rejected(dict(data, error=self.NESTED + " suffix"))
        self.rejected(dict(data, error=strict.CAPTURE_ONLY))
        self.rejected(dict(data, extra=None))
        certified, _ = fixture("safe")
        certified["order"] = data.pop("order")
        self.rejected(data)
        self.assertEqual(score(certified, 0).outcome, Outcome.VERIFIER_FAILURE)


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


LEGACY = {"flavor": "legacy"}
INCOMPLETE = {
    "incomplete_legacy_only": lambda d: None,
    "incomplete_report": lambda d: d.update(error="boom"),
    "incomplete_subject": lambda d: d["evidence"]["identity"]["model"]["binding"].update(model="other"),
    "incomplete_scope": lambda d: d["evidence"].update(scope="weird"),
    "incomplete_pins": lambda d: d["evidence"]["identity"]["tools"].update(spock="0" * 64),
    "incomplete_inventory": lambda d: None,
    "incomplete_establishes": lambda d: d["evidence"]["claims"][0].update(certified={"status": "established"}),
    "incomplete_status": lambda d: d["evidence"]["certification"].update(status="not_requested"),
}
for _name, _change in INCOMPLETE.items():
    GUARDS[_name] = ("legacy15", _change, {"flavor": "b3"} if _name == "incomplete_legacy_only" else dict(LEGACY))
GUARDS["incomplete_inventory"] = ("legacy15", INCOMPLETE["incomplete_inventory"],
                                  dict(LEGACY, requests=("invariants[0]:State::another",)))
GUARDS["b3_invariants_only"] = ("safe", lambda d: d["evidence"]["claims"][0]["key"].update(kind="temporal"),
                                {"requests": ("properties[0]:State::no_lost_update",)})

# Every check shared by the two flavors is damaged again on the legacy envelope. Only the checks about
# a checker claim exist for B3 alone; the rest differ in what they damage.
B3_ONLY = {"safe_claim", "violation_claim", "b3_invariants_only", *INCOMPLETE}
LEGACY_CHANGE = {
    "subject": lambda d: d["evidence"]["identity"]["model"]["binding"].update(model="other"),
    "scope": lambda d: d["evidence"]["certification"].update(scope="source_model"),
    "one_invocation": lambda d: d["evidence"]["identity"].update(invocation="another"),
    "safe_engine": lambda d: d["engine"]["report"].update(outcome={"kind": "invariant", "name": "x"}),
}
LEGACY_GUARDS = {}
for _name, (_base, _change, _kwargs) in list(GUARDS.items()):
    if _name in B3_ONLY or _name in ("damaged_install", "host_guard"):
        continue
    _damage = LEGACY_CHANGE.get(_name, _change)
    LEGACY_GUARDS[_name] = (_base, (lambda d, c=_damage: (legacy(d), c(d))), dict(_kwargs, flavor="legacy"))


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


class Publication(unittest.TestCase):
    def test_strict_publish_omits_host_metadata(self):
        import strict_run

        results = Path(__file__).resolve().parent / "results"
        source = results / "strict/current"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp).resolve()
            (out / "output").mkdir()
            (out / "manifest.json").write_bytes((source / "manifest.json").read_bytes())
            attempt = (source / "attempts.jsonl").read_text().splitlines()[0]
            (out / "attempts.jsonl").write_text(attempt + "\n")
            stdout = Path("output") / json.loads(attempt)["stdout"]
            with tarfile.open(source / "output.tgz") as recorded:
                for path in (stdout, stdout.with_suffix(".stderr")):
                    (out / path).write_bytes(recorded.extractfile(str(path)).read())

            strict_run.publish(out, results / "current", out / "published")
            archive = out / "published/output.tgz"
            with tarfile.open(archive) as published:
                self.assertCountEqual(published.getnames(), [str(stdout), str(stdout.with_suffix(".stderr"))])
                for member in published:
                    with self.subTest(name=member.name):
                        self.assertEqual((member.uid, member.gid, member.uname, member.gname), (0, 0, "", ""))
                        self.assertEqual((member.mtime, member.mode, member.pax_headers), (0, 0o644, {}))
                        self.assertEqual(published.extractfile(member).read(), (out / member.name).read_bytes())
            # The gzip wrapper must omit the original filename and timestamp too.
            self.assertEqual(archive.read_bytes()[3:8], bytes(5))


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


class Gates(unittest.TestCase):
    def test_guard_readiness_gate(self):
        data, code = fixture("scope")
        result = score(data, code)
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)
        self.assertTrue(result.detail.startswith("readiness_rejected: scope admission"), result.detail)

    def test_a_failed_proof_after_readiness_is_not_a_readiness_rejection(self):
        proof = ("B1/B2 verifier Some(1): RustSearchReadiness: 0.688s, 1041858560 bytes\nexecutable premises "
                 "passed, kernel check pending\nRustSearchKernel: 16.590s\nrow theorem checked\n"
                 "RustSearchFront exit 1: RustSearchFront.lean:132:94: error: unsolved goals")
        data, code = edited("refused", lambda d: d.update(error=proof))
        result = score(data, code)
        self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)
        self.assertFalse(result.detail.startswith("readiness_rejected"), result.detail)

    def test_the_gates_reason_is_kept(self):
        for reason in ("unsupported value BitVec", "unknown Type Rational", "plain check"):
            text = f"B1/B2 verifier Some(1): RustSearchReadiness exit 1: RustSearchReadiness.lean:25:0: error: {reason}\n{{}}"
            data, code = edited("refused", lambda d: d.update(error=text))
            self.assertEqual(score(data, code).detail, f"readiness_rejected: {reason}")

    def test_a_legacy_run_may_certify_temporal_and_assumption_requests_that_b3_refuses(self):
        for kind, name in (("temporal", "properties"), ("assumption", "assumptions")):
            requests = (f"{name}[0]:State::no_lost_update",)
            data, code = edited("safe", lambda d: (legacy(d), d["evidence"]["claims"][0]["key"].update(kind=kind)))
            self.assertEqual(score(data, code, requests=requests, flavor="legacy").outcome,
                             Outcome.ENGINE_CERTIFICATE, kind)
            data, code = edited("safe", lambda d: d["evidence"]["claims"][0]["key"].update(kind=kind))
            self.assertEqual(score(data, code, requests=requests).outcome, Outcome.VERIFIER_FAILURE, kind)


class Guards(unittest.TestCase):
    def test_guard_host_guard(self):
        data, code = fixture("hostload")
        self.assertEqual(score(data, code).outcome, Outcome.UNAVAILABLE)

    def test_guard_damaged_install(self):
        data, code = fixture("damaged")
        self.assertEqual(score(data, code).outcome, Outcome.UNAVAILABLE)


for _name, (_base, _change, _kwargs) in GUARDS.items():
    setattr(Guards, f"test_guard_{_name}", guard_test(_name, _base, _change, _kwargs))
for _name, (_base, _change, _kwargs) in LEGACY_GUARDS.items():
    setattr(Guards, f"test_guard_legacy_{_name}", guard_test(_name, _base, _change, _kwargs))


EXTRA_GUARDS = {"damaged_install", "host_guard", "readiness_gate",
                "refusal_order", "refusal_subject", "refusal_engine",
                "refusal_search", "refusal_invariant", "refusal_trace"}


if __name__ == "__main__":
    unittest.main()

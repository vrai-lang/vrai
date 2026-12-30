"""Offline controls for joining complete, separately pinned settings exports."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from supplemental import check, settings
import trace_controls
from cases import BIN, DUMPS, FLAGS
from test_decl_evidence import captures, result
from test_rank_evidence import case
from validate import unique

REVISION = "ab" * 20
KINDS = ("trace", "rank")


class Settings(unittest.TestCase):
    def setUp(self) -> None:
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.packets = {}
        self.pins = {}
        for kind in KINDS:
            tools = {name: sha256((kind + name).encode()).hexdigest() for name in (BIN, *DUMPS, "lean")}
            self.packets[kind] = dict(diagnostic=kind + "-controls", revision=REVISION,
                                      run=sha256(kind.encode()).hexdigest()[:32], tools=tools,
                                      profiles=DUMPS, flags=FLAGS, ordinary=["--json", "--no-cache"])
        traces = captures()
        groups = trace_controls.groups(trace_controls.declaration_rows(traces))
        self.packets["trace"].update(cases=traces, groups=groups)
        self.packets["rank"]["cases"] = dict(
            decreasing=case("decreasing", "distance", "RankingStatementV11.Eventually.Certified", "cd" * 32),
            constant_rank=case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "ef" * 32))
        for kind in KINDS:
            self.save(kind, self.packets[kind])

    def paths(self, kind: str) -> tuple[Path, Path]:
        return self.home / kind, self.home / (kind + ".pins")

    def save(self, kind: str, packet: dict) -> None:
        path, pins_path = self.paths(kind)
        raw = (json.dumps(packet) + "\n").encode()
        path.write_bytes(raw)
        pins = {key: packet[key] for key in ("revision", "run", "tools") if key in packet}
        self.pins[kind] = dict(pins, sha256=sha256(raw).hexdigest())
        pins_path.write_text(json.dumps(self.pins[kind]))

    def reuse_trace_request(self, model: str, ranking: str) -> None:
        request = result(self.packets["trace"]["cases"][model])["receipt"]["request"]
        rank = deepcopy(self.packets["rank"])
        record = rank["cases"][ranking]
        answer = result(record)
        receipt = answer["receipt"]
        for owner in (receipt, answer["projected_rank"], receipt["projected_rank"], *record["attempts"]):
            owner["request"] = request
        self.save("rank", rank)

    def invoke(self, kinds=KINDS, revision=REVISION, flags=(), env=None) -> subprocess.CompletedProcess:
        args = [sys.executable, "-B", *flags, settings.__file__, revision]
        for kind in kinds:
            args.extend(["--" + kind, *self.paths(kind)])
        return subprocess.run(args, env=env, capture_output=True, text=True)

    def reject(self, message: str, **options) -> None:
        proc = self.invoke(**options)
        self.assertEqual((proc.returncode, proc.stdout), (2, ""), proc.stderr)
        self.assertIn(message, proc.stderr)

    def test_one_row_per_setting_preserves_bindings_and_projection(self) -> None:
        proc = self.invoke()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        report = json.loads(proc.stdout, object_pairs_hook=unique)
        self.assertEqual(report.keys(), {"diagnostic", "revision", "recorded", "rows"})
        self.assertIs(report["diagnostic"], True)
        self.assertEqual(report["revision"], REVISION)
        self.assertEqual(report["recorded"], self.pins)
        rows = report["rows"]
        counts = {"setting.hidden": 2, "setting.inputs": 5, "setting.environment": 7, "setting.log": 4}
        self.assertEqual(rows.keys(), {*counts, "setting.rankings"})
        self.assertIs(rows["setting.hidden"]["registered"], True)
        trace = self.packets["trace"]
        for key, count in counts.items():
            row = rows[key]
            self.assertEqual((row["producer"], row["evidence"]), ("trace", "declaration only"))
            self.assertEqual(len(row["cases"]), count)
            requests = trace["groups"][key.removeprefix("setting.")]["requests"]
            self.assertEqual(row["cases"].keys(), requests.keys())
            for model, request in requests.items():
                answer = result(trace["cases"][model])
                self.assertEqual(row["cases"][model], dict(request=request, safety=answer["status"],
                                                           trace=answer["trace"]))
        rank = rows["setting.rankings"]
        self.assertEqual((rank["producer"], rank["evidence"]), ("rank", "projected ranking only"))
        self.assertEqual(rank["cases"].keys(), {"decreasing", "constant_rank"})
        for model, record in self.packets["rank"]["cases"].items():
            expected = result(record)
            self.assertEqual(rank["cases"][model], dict(
                ordinary={"kind": "ok"}, status="verified-projected",
                projected_rank=expected["projected_rank"], scope=expected["scope"]))

    def test_report_rejects_request_reuse_across_individually_valid_packets(self) -> None:
        trace, rank = self.paths("trace"), self.paths("rank")
        declarations, _ = check.read_packet(*trace, trace_controls.validate_packet)
        for model in declarations["cases"]:
            for ranking in self.packets["rank"]["cases"]:
                with self.subTest(model=model, ranking=ranking):
                    self.reuse_trace_request(model, ranking)
                    check.read_packet(*rank, check.rank_controls.validate_packet)
                    with self.assertRaisesRegex(ValueError, "reused request"):
                        settings.report(REVISION, trace, rank)

    def test_cli_rejects_reused_requests_in_either_order(self) -> None:
        for model, ranking in (("hidden_ok", "decreasing"), ("ordered_environment", "constant_rank")):
            self.reuse_trace_request(model, ranking)
            for kinds in (KINDS, KINDS[::-1]):
                with self.subTest(model=model, ranking=ranking, kinds=kinds):
                    self.reject("reused request", kinds=kinds)

    def test_multiple_attempts_for_one_rank_request_preserve_rows(self) -> None:
        trace, rank = self.paths("trace"), self.paths("rank")
        original = settings.report(REVISION, trace, rank)
        attempts = self.packets["rank"]["cases"]["constant_rank"]["attempts"]
        attempts.append(dict(attempts[0], route="proposed"))
        self.save("rank", self.packets["rank"])
        self.assertEqual(settings.report(REVISION, trace, rank)["rows"], original["rows"])

    def test_requires_both_packets_exactly_once(self) -> None:
        for kind in KINDS:
            self.reject("required", kinds=(kind,))
            self.reject("exactly once", kinds=(*KINDS, kind))

    def test_cross_revision_or_wrong_checkout_even_with_valid_pins(self) -> None:
        other = "12" * 20
        self.reject("requested revision", revision=other)
        self.save("rank", dict(self.packets["rank"], revision=other))
        self.reject("requested revision")

    def test_missing_duplicate_or_reused_run(self) -> None:
        path = self.home / "rank.pins"
        path.write_text('{"run":"stale",' + path.read_text()[1:])
        self.reject("duplicate evidence key")
        rank = self.packets["rank"].copy()
        del rank["run"]
        self.save("rank", rank)
        self.reject("expected revision, run")
        path.write_text(json.dumps(dict(self.pins["rank"], run="a" * 32)))
        self.reject("wrong diagnostic")
        self.save("rank", dict(rank, run=self.packets["trace"]["run"]))
        self.reject("reused collection run")

    def test_duplicate_run_in_rehashed_packet(self) -> None:
        path = self.home / "trace"
        raw = b'{"run":"stale",' + path.read_bytes()[1:]
        path.write_bytes(raw)
        pins = dict(self.pins["trace"], sha256=sha256(raw).hexdigest())
        (self.home / "trace.pins").write_text(json.dumps(pins))
        self.reject("duplicate evidence key")

    def test_each_export_needs_its_own_raw_tool_and_run_pins(self) -> None:
        for kind, other in (KINDS, KINDS[::-1]):
            path = self.home / (kind + ".pins")
            for key, message in (("sha256", "raw digest"), ("tools", "tool digests"), ("run", "collection run")):
                with self.subTest(kind=kind, key=key):
                    path.write_text(json.dumps(self.pins[kind] | {key: self.pins[other][key]}))
                    self.reject(message)
            path.write_text(json.dumps(self.pins[kind]))

    def test_rehashed_owner_order_decoder_and_position_in_both_copies(self) -> None:
        for model, field in (("ordered_environment", "owners"), ("ordered_inputs", "inputs"),
                             ("decoder_swap", "log"), ("hidden_bad", "hidden")):
            with self.subTest(model=model):
                trace = deepcopy(self.packets["trace"])
                answer = result(trace["cases"][model])
                for owner in (answer, answer["receipt"]):
                    binding = owner["trace"][field]
                    if field == "owners":
                        binding.reverse()
                    elif field == "inputs":
                        binding["names"].reverse()
                    elif field == "log":
                        binding["names"] = ["line"]
                    else:
                        binding["position"] = 4.0
                self.save("trace", trace)
                self.reject("wrong safety answer")

    def test_failed_decrease_cannot_refute_the_eventuality_or_use_boolean_index(self) -> None:
        for fault in ("failure", "index"):
            with self.subTest(fault=fault):
                rank = deepcopy(self.packets["rank"])
                answer = result(rank["cases"]["constant_rank"])
                if fault == "failure":
                    answer["failure"] = {"propertyFalse": {"index": 0, "position": 4}}
                else:
                    for owner in (answer, answer["receipt"]):
                        owner["projected_rank"]["selection"]["index"] = False
                self.save("rank", rank)
                self.reject("evidence")

    def test_audit_and_replay_must_be_positive_integers(self) -> None:
        for kind, model in (("trace", "log_bad"), ("rank", "constant_rank")):
            for key, value in (("audit", 0), ("audit", True), ("replay", 0), ("replay", 1.0)):
                with self.subTest(kind=kind, key=key, value=value):
                    packet = deepcopy(self.packets[kind])
                    packet["cases"][model]["attempts"][-1][key] = value
                    self.save(kind, packet)
                    if kind == "trace":
                        self.reject("wrong safety attempt")
                    else:
                        self.reject("audit mismatch" if value == 0 else "malformed attempt")
            self.save(kind, self.packets[kind])

    def test_ordinary_record_cannot_add_unchecked_claims(self) -> None:
        trace = self.packets["trace"]
        trace["cases"]["log_ok"]["stock"][1]["conformance"] = True
        self.save("trace", trace)
        self.reject("unexpected ordinary field")

    def test_optimized_python_refuses_before_output(self) -> None:
        for flags, env in [(("-OO",), None), ((), dict(os.environ, PYTHONOPTIMIZE="2"))]:
            with self.subTest(flags=flags):
                proc = self.invoke(flags=flags, env=env)
                self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                 (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    unittest.main()

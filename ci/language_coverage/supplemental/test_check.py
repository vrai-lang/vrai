"""Exercise the offline CLI with independently pinned synthetic collections."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check.py")
sys.path.insert(0, str(SCRIPT.resolve().parents[1]))
from cases import BIN, DUMPS, FLAGS
from test_decl_evidence import captures, result
from test_rank_evidence import case


class PacketFiles(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.pins = {}
        self.packets = {}
        for kind, digit in (("trace", "a"), ("rank", "b")):
            tools = {name: sha256((kind + name).encode()).hexdigest() for name in (BIN, *DUMPS, "lean")}
            pins = dict(revision=digit * 40, run=digit * 32, tools=tools)
            self.packets[kind] = dict(diagnostic=kind + "-controls", **pins, profiles=DUMPS,
                                      flags=FLAGS, ordinary=["--json", "--no-cache"])
            self.pins[kind] = pins

        traces = captures()
        groups = {}
        for name, record in traces.items():
            setting = "log" if name.startswith("decoder") else name.removeprefix("ordered_").split("_")[0]
            group = groups.setdefault(setting, dict(evidence="declaration only", requests={}))
            group["requests"][name] = record["attempts"][0]["request"]
        self.packets["trace"].update(cases=traces, groups=groups)
        self.packets["rank"]["cases"] = dict(
            decreasing=case("decreasing", "distance", "RankingStatementV11.Eventually.Certified", "cd" * 32),
            constant_rank=case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "ef" * 32))
        for kind in self.packets:
            self.save(kind)

    def save(self, kind):
        raw = (json.dumps(self.packets[kind]) + "\n").encode()
        (self.home / kind).write_bytes(raw)
        self.pins[kind]["sha256"] = sha256(raw).hexdigest()
        (self.home / (kind + ".pins")).write_text(json.dumps(self.pins[kind]))

    def paths(self, kind):
        return self.home / kind, self.home / (kind + ".pins")


class Supplemental(PacketFiles):
    def invoke(self, *kinds, flags=(), env=None):
        args = []
        for kind in kinds:
            args.extend(["--" + kind, *self.paths(kind)])
        return subprocess.run([sys.executable, "-B", *flags, SCRIPT, *args], env=env,
                              capture_output=True, text=True)

    def reject(self, *kinds, reason=None):
        proc = self.invoke(*kinds)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertEqual(proc.stdout, "")
        if reason:
            self.assertIn(reason, proc.stderr)

    def test_one_or_both_collections_keep_separate_provenance_and_scope(self):
        for kinds in (("trace",), ("rank",), ("trace", "rank")):
            with self.subTest(kinds=kinds):
                proc = self.invoke(*kinds)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                report = json.loads(proc.stdout)
                self.assertEqual(report.keys(), {"diagnostic", "auxiliary"})
                self.assertIs(report["diagnostic"], True)
                groups = report["auxiliary"]
                unavailable = {"evidence": "unavailable"}
                self.assertEqual(groups["grade"], unavailable)
                trace = groups["declaration"]
                if "trace" in kinds:
                    self.assertEqual(trace["recorded"], self.pins["trace"])
                    self.assertEqual(trace["evidence"], "declaration only")
                    self.assertEqual(trace["groups"], self.packets["trace"]["groups"])
                    self.assertEqual(trace["groups"].keys(), {"hidden", "inputs", "environment", "log"})
                    self.assertEqual(sum(len(g["requests"]) for g in trace["groups"].values()), 18)
                else:
                    self.assertEqual(trace, unavailable)
                rank = groups["projected_ranking"]
                if "rank" in kinds:
                    self.assertEqual(rank["recorded"], self.pins["rank"])
                    self.assertEqual(rank["evidence"], "projected ranking only")
                    self.assertEqual(rank["cases"].keys(), {"decreasing", "constant_rank"})
                    for name, record in self.packets["rank"]["cases"].items():
                        expected = result(record)
                        self.assertEqual(rank["cases"][name], dict(
                            ordinary={"kind": "ok"}, status="verified-projected",
                            projected_rank=expected["projected_rank"], scope=expected["scope"]))
                else:
                    self.assertEqual(rank, unavailable)

    def test_ordinary_records_allow_explicit_null_back_to(self):
        for kind, model in (("trace", "log_ok"), ("rank", "constant_rank")):
            self.packets[kind]["cases"][model]["stock"][1]["back_to"] = None
            self.save(kind)
        proc = self.invoke("trace", "rank")
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_rehashed_trace_cannot_claim_ordinary_conformance(self):
        self.packets["trace"]["cases"]["log_ok"]["stock"][1]["conformance"] = True
        self.save("trace")
        for kinds in (("trace",), ("trace", "rank")):
            with self.subTest(kinds=kinds):
                self.reject(*kinds, reason="unexpected ordinary field")

    def test_rehashed_rank_cannot_add_an_ordinary_grade(self):
        ordinary = self.packets["rank"]["cases"]["constant_rank"]["stock"][1]
        ordinary["test_grade"] = dict(grade=dict(matched=True))
        self.save("rank")
        for kinds in (("rank",), ("trace", "rank")):
            with self.subTest(kinds=kinds):
                self.reject(*kinds, reason="unexpected ordinary field")

    def test_requires_one_of_each_supplied_kind(self):
        self.reject()
        self.reject("trace", "trace")
        self.reject("rank", "rank")

    def test_swapped_packets_even_with_their_own_pins(self):
        self.packets["trace"], self.packets["rank"] = self.packets["rank"], self.packets["trace"]
        self.pins["trace"], self.pins["rank"] = self.pins["rank"], self.pins["trace"]
        for kind in self.packets:
            self.save(kind)
            self.reject(kind, reason="wrong diagnostic")

    def test_external_pins_are_required_even_for_valid_packets(self):
        for kind, other in (("trace", "rank"), ("rank", "trace")):
            path = self.home / (kind + ".pins")
            for field, reason in (("tools", "tool digests"), ("run", "collection run"),
                                  ("revision", "revision"), ("sha256", "digest")):
                with self.subTest(kind=kind, field=field):
                    path.write_text(json.dumps(self.pins[kind] | {field: self.pins[other][field]}))
                    self.reject("trace", "rank", reason=reason)
            path.write_text(json.dumps(self.pins[kind]))

    def test_raw_digest_includes_line_endings(self):
        for kind in self.packets:
            path = self.home / kind
            path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
            self.reject("trace", "rank", reason="digest")
            self.save(kind)

    def test_duplicate_pin_cannot_hide_a_different_run(self):
        path = self.home / "rank.pins"
        path.write_text('{"run":"stale",' + path.read_text()[1:])
        self.reject("trace", "rank", reason="duplicate evidence key")

    def test_rehashed_decoder_and_owner_edits_in_both_copies(self):
        for field in ("log", "owners"):
            with self.subTest(field=field):
                answer = result(self.packets["trace"]["cases"]["decoder_swap"])
                for owner in (answer, answer["receipt"]):
                    if field == "log":
                        owner["trace"]["log"]["names"] = ["line"]
                    else:
                        owner["trace"]["owners"][0][1] = "system"
                self.save("trace")
                self.reject("trace", "rank", reason="wrong safety answer")
                self.packets["trace"]["cases"] = captures()

    def test_failed_decrease_cannot_refute_eventual_success(self):
        answer = result(self.packets["rank"]["cases"]["constant_rank"])
        answer["failure"] = {"propertyFalse": {"index": 0, "position": 4}}
        self.save("rank")
        self.reject("trace", "rank", reason="invalid receipt")

    def test_optimized_python_refuses_valid_packets_before_output(self):
        for flags, env in [(("-OO",), None), ((), dict(os.environ, PYTHONOPTIMIZE="2"))]:
            with self.subTest(flags=flags):
                proc = self.invoke("trace", "rank", flags=flags, env=env)
                self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                 (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    unittest.main()

"""Exercise a captured CLI packet. With --live-edits also run the CLI on each edit."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from contextlib import chdir
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from trace_observations import check


class TraceObservations(unittest.TestCase):
    live_edits = False

    @classmethod
    def setUpClass(cls) -> None:
        raw = sys.stdin.buffer.read()
        cls.run_id = check.CORPUS["decode_record"](raw)["run"]
        cls.binary = check.digest(check.BIN)
        cls.checksum = sha256(raw).hexdigest()
        cls.original = check.validate_packet(raw, cls.run_id, cls.binary, cls.checksum)

    def setUp(self) -> None:
        self.packet = deepcopy(self.original)
        self.traces = self.packet["observations"]
        self.source = self.packet["source_only"]

    def reject(self, reason: str) -> None:
        # Recompute the transport checksum so the semantic check must catch the edit.
        raw = json.dumps(self.packet).encode()
        with self.assertRaisesRegex(ValueError, reason):
            check.validate_packet(raw, self.run_id, self.binary, sha256(raw).hexdigest())

    def test_crossed_matches_and_exchanged_divergences(self) -> None:
        for suffix in ("ok", "bad"):
            with self.subTest(suffix=suffix):
                left, right = "hole_" + suffix, "component_" + suffix
                self.traces[left], self.traces[right] = self.traces[right], self.traces[left]
                self.reject("wrong trace invocation")
                self.traces[left], self.traces[right] = self.traces[right], self.traces[left]

    def test_divergences_with_correct_paths_but_exchanged_misses(self) -> None:
        hole, component = (self.traces[name]["report"] for name in ("hole_bad", "component_bad"))
        hole["outcome"], component["outcome"] = component["outcome"], hole["outcome"]
        self.reject("wrong trace result")

    def test_same_paths_with_different_bytes(self) -> None:
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / check.FIRST).mkdir(parents=True)
            (root / check.SOURCE).write_bytes(Path(check.SOURCE).read_bytes())
            for name, text, code, matched in (
                ("hole_ok", check.TRACES["component_ok"].text, 0, 2),
                ("component_ok", check.TRACES["hole_ok"].text, 0, 2),
                ("hole_bad", check.TRACES["component_bad"].text, 14, 1),
                ("component_bad", check.TRACES["hole_bad"].text, 14, 1),
                ("hole_ok", b"0 n = (_, 0)\n", 0, 1),
                ("component_bad", b"0 n.1 = 0\n1 n.0 = 2\n", 14, 1),
                ("hole_bad", b"0 n = (_, 0)\n1 n = (_, 4)\n", 14, 1),
            ):
                with self.subTest(name=name, text=text):
                    trace = f"{check.FIRST}/{name}.trace"
                    (root / trace).write_bytes(text)
                    # A stale report must fail against the changed file. Transplanting
                    # its new digest into the old packet must fail on the original too.
                    with chdir(root), self.assertRaisesRegex(ValueError, "wrong trace or source bytes"):
                        check.validate_trace(name, self.traces[name])
                    self.traces[name] = deepcopy(self.original["observations"][name])
                    self.traces[name]["files"][trace] = check.digest(root / trace)
                    self.reject(f"{name}: wrong trace or source bytes")
                    self.traces[name] = self.original["observations"][name]
                    print("rejected stale", name, repr(text), file=sys.stderr)

                    if not self.live_edits:
                        continue
                    changed = check.observe(name, root)
                    report = changed["report"]
                    self.assertEqual(changed["files"][trace], sha256(text).hexdigest())
                    self.assertEqual((changed["exit"], report["matched"]), (code, matched))
                    self.assertEqual(report["outcome"]["kind"], "diverges" if code else "matches")
                    if code:
                        self.assertEqual(report["outcome"]["line"], 2)
                    self.traces[name] = changed
                    self.reject(f"{name}: wrong trace or source bytes")
                    self.traces[name] = self.original["observations"][name]
                    print("rejected", name, repr(text), "exit", code, "matched", matched, file=sys.stderr)

    def test_missing_or_extra_evidence(self) -> None:
        for observations in ({}, {**self.traces, "source": self.source}, {"hole_ok": self.traces["hole_ok"]}):
            self.packet["observations"] = observations
            self.reject("wrong observation set")

    def test_changed_source_or_model(self) -> None:
        case = self.traces["hole_ok"]
        case["files"][check.SOURCE] = "a" * 64
        self.reject("wrong trace or source bytes")
        case["files"][check.SOURCE] = check.SOURCE_SHA
        case["report"]["model"] = "component_bad"
        self.reject("wrong trace result")
        case["command"][-2] = "component_bad"
        self.reject("wrong trace invocation")

    def test_complete_typed_trace_results(self) -> None:
        for name, path, value in (
            ("hole_ok", ("exit",), False),
            ("hole_ok", ("report", "matched"), 1),
            ("component_ok", ("report", "matched"), 2.0),
            ("component_bad", ("exit",), 0),
            ("hole_bad", ("report", "outcome", "line"), 1),
            ("component_bad", ("report", "outcome", "line"), 2.0),
            ("hole_ok", ("report", "trace"), self.traces["component_ok"]["report"]["trace"]),
            ("component_ok", ("report", "behavior", 1, "state", "n", 1), True),
            ("component_bad", ("report", "coverage", "missing_actions"), []),
            ("hole_bad", ("report", "unchecked"), ["State::safe"]),
        ):
            with self.subTest(name=name, path=path):
                self.traces[name] = deepcopy(self.original["observations"][name])
                target = self.traces[name]
                for key in path[:-1]:
                    target = target[key]
                target[path[-1]] = value
                self.reject(f"{name}: wrong trace result")
                self.traces[name] = self.original["observations"][name]

    def test_stale_packet_even_with_identical_verdicts(self) -> None:
        self.packet["run"] = "a" * 32
        self.reject("stale run or binary")
        self.packet["run"] = self.run_id
        self.packet["binary"] = "f" * 64
        self.reject("stale run or binary")
        self.packet["binary"] = self.binary
        self.traces["hole_ok"]["report"]["seconds"] += 1
        raw = (json.dumps(self.packet, sort_keys=True, separators=(",", ":")) + "\n").encode()
        with self.assertRaisesRegex(ValueError, "changed packet"):
            check.validate_packet(raw, self.run_id, self.binary, self.checksum)

    def test_source_receipt_cannot_replace_or_supplement_trace(self) -> None:
        case = self.traces["component_ok"]
        certificate = self.source["certificate"]
        self.traces["component_ok"] = certificate
        self.reject("wrong trace invocation")
        self.traces["component_ok"] = case
        case["report"]["receipt"] = certificate["report"]["result"]["receipt"]
        self.reject("wrong trace result")

    def test_no_observation_on_either_source_command(self) -> None:
        trace = self.traces["hole_ok"]["report"]["trace"]
        for key in ("ordinary", "certificate"):
            command = self.source[key]["command"]
            command.insert(3, trace)
            self.reject("wrong source-only invocation")
            command.pop(3)
            self.source[key]["files"][trace] = self.traces["hole_ok"]["files"][trace]
            self.reject("wrong source-only invocation")
            del self.source[key]["files"][trace]

    def test_ordinary_invariant_cannot_report_a_trace(self) -> None:
        self.source["ordinary"]["report"]["trace"] = self.traces["hole_ok"]["report"]["behavior"]
        self.reject("wrong invariant check")

    def test_source_receipt_requires_its_own_audit(self) -> None:
        self.source["attempts"][-1]["request"] = "0" * 64
        self.reject("attempt for another request")

    def test_source_proof_must_match_the_audited_route(self) -> None:
        result = self.source["certificate"]["report"]["result"]
        final = self.source["attempts"][-1]
        route = final["route"]
        final["route"] = "whole" if result["engine"] == "induction" else "proposed"
        self.reject("wrong invariant route")
        final["route"] = route
        final["omitted"] = [["invariants", 2]]
        self.reject("wrong invariant route")


class Optimization(unittest.TestCase):
    def test_both_scripts_refuse_before_collection(self) -> None:
        for script in ("check.py", "test_check.py"):
            for flags in (["-O"], ["-OO"], []):
                with self.subTest(script=script, flags=flags):
                    env = os.environ.copy()
                    if not flags:
                        env["PYTHONOPTIMIZE"] = "2"
                    proc = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name(script)],
                                          env=env, stdin=subprocess.DEVNULL, capture_output=True)
                    self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                     (1, b"", b"corpus checks require assertions\n"))
                    print(script, flags[0] if flags else "PYTHONOPTIMIZE=2", "exit 1, empty stdout", file=sys.stderr)


if __name__ == "__main__":
    if "--live-edits" in sys.argv:
        sys.argv.remove("--live-edits")
        TraceObservations.live_edits = True
    unittest.main()

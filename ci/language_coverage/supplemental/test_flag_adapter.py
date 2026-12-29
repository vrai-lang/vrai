"""Offline controls through the supplemental reader and the real flag validators."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

COVERAGE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(COVERAGE))
from supplemental import flag_adapter as adapter
from supplemental import check as reader

VALIDATE = {"guard": adapter.validate_guard_packet, "pattern": adapter.validate_pattern_packet}
OBSERVE = {"guard": adapter.guard_observations, "pattern": adapter.pattern_observations}


def examples() -> dict[str, dict]:
    # The producer's synthetic fixture builder imports its own local check.py.
    # Keep that import in its own interpreter, away from the frontend's check.py.
    source = """import json
from test_check import example
print(json.dumps(dict(guard=example("guard_match"), pattern=example("pattern"))))
"""
    raw = subprocess.check_output([sys.executable, "-B", "-c", source],
                                  cwd=COVERAGE.parent / "language_pairs/flag_profiles")
    packets = json.loads(raw)
    packets["pattern"]["run"] = "ef" * 16
    return packets


class FlagAdapter(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixtures = examples()

    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.packets = deepcopy(self.fixtures)

    def read(self, kind: str, *, as_kind: str | None = None, ending: bytes = b"\n",
             pins: dict | None = None) -> dict:
        packet = self.packets[kind]
        data = self.home / kind
        record = self.home / (kind + ".pins")
        raw = json.dumps(packet, sort_keys=True).encode() + ending
        data.write_bytes(raw)
        # Even mutated packets get matching hashes unless the test overrides a pin.
        external = dict(revision=packet["revision"], run=packet["run"], tools=packet["tools"],
                        sha256=sha256(raw).hexdigest())
        record.write_text(json.dumps(external | (pins or {})))
        return reader.read_packet(data, record, VALIDATE[as_kind or kind])[0]

    def test_ordered_witnesses_keep_profiles_model_lowerings_and_negative_control(self):
        guard, pattern = self.read("guard"), self.read("pattern")
        adapter.validate_join(guard, pattern)
        self.assertEqual(Path(reader.trace_controls.check.__file__).resolve(),
                         COVERAGE.parents[1] / "formal/experimental/f0/frontend/cli/check.py")
        for kind, packet, key, stem, refusal in [
            ("guard", guard, "flag.experimental-action-guards", "guard_match", "unsupported action match guards"),
            ("pattern", pattern, "flag.experimental-predicate-patterns", "pattern", "unsupported predicate patterns"),
        ]:
            with self.subTest(kind=kind):
                row, = OBSERVE[kind](packet)
                self.assertEqual(row.key, key)
                self.assertEqual(row.controls, [packet["isolation"]])
                (good, bad), = row.pairs
                self.assertEqual([good["model"], bad["model"]], [stem + "_ok", stem + "_bad"])
                self.assertEqual([good["verdict"], bad["verdict"]], ["verified-full", "refuted"])
                for side in (good, bad):
                    case = packet["cases"][side["model"]]
                    answer = case["answer"][1]
                    self.assertEqual(side["entry"], case["command"][2])
                    self.assertEqual(side["profile"], answer["profile"])
                    self.assertEqual(side["receipt"], answer["result"]["receipt"])
                    self.assertEqual(side["request"], case["attempts"][-1]["request"])
                    self.assertEqual(side["ordinary"], case["stock"][1]["outcome"])
                    self.assertEqual(side["features"], packet["features"])
                    self.assertEqual(side["lowering"], {"stock/release": refusal, "stock/gate": refusal,
                                                        stem + "/gate": None})
        self.assertEqual(self.packets, self.fixtures)

    def test_swapping_both_packet_and_pins_still_fails(self):
        for kind, other in (("guard", "pattern"), ("pattern", "guard")):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "expected flag"):
                self.read(kind, as_kind=other)
            with self.assertRaisesRegex(ValueError, "expected flag"):
                OBSERVE[other](self.read(kind))
        with self.assertRaisesRegex(ValueError, "swapped flag"):
            adapter.validate_join(self.read("pattern"), self.read("guard"))

    def test_separate_pins_and_exact_line_framing(self):
        for kind in VALIDATE:
            for ending in (b"", b"\r\n", b"\n\n"):
                with self.subTest(kind=kind, ending=ending), self.assertRaisesRegex(ValueError, "LF-terminated"):
                    self.read(kind, ending=ending)
            for field, value, reason in [
                ("extra", 1, "expected revision"), ("sha256", "0" * 64, "wrong raw digest"),
                ("run", "aa" * 16, "wrong collection run"), ("revision", "ff" * 20, "wrong revision"),
                ("tools", {}, "wrong tool digests"),
            ]:
                with self.subTest(kind=kind, pin=field), self.assertRaisesRegex(ValueError, reason):
                    self.read(kind, pins={field: value})

    def test_distinct_runs_and_requests_even_across_revisions(self):
        guard = self.read("guard")
        pattern = self.packets["pattern"]
        pattern["revision"] = "ba" * 20
        adapter.validate_join(guard, self.read("pattern"))
        run = pattern["run"]
        pattern["run"] = guard["run"]
        with self.assertRaisesRegex(ValueError, "reused collection run"):
            adapter.validate_join(guard, self.read("pattern"))
        pattern["run"] = run
        request = guard["cases"]["guard_match_bad"]["attempts"][-1]["request"]
        case = pattern["cases"]["pattern_ok"]
        case["attempts"][-1]["request"] = request
        result = case["answer"][1]["result"]
        result["receipt"]["request"] = result["temporal"]["request"] = request
        independently_valid = self.read("pattern")
        with self.assertRaisesRegex(ValueError, "reused request"):
            adapter.validate_join(guard, independently_valid)

    def test_rehashed_cases_must_still_pass_the_producer(self):
        for kind, stem in (("guard", "guard_match"), ("pattern", "pattern")):
            good, bad = stem + "_ok", stem + "_bad"
            slot = ["predicateFalse", "slot"] if kind == "guard" else ["propertyFalse", "index"]
            for path, value, reason in [
                (["features", stem + "/gate"], [], "wrong feature set"),
                (["isolation", "lowered"], {}, "wrong lowering"),
                (["lowering", stem + "/gate", "inventory"], [], "wrong lowering"),
                (["cases", good, "lowered"], [None, None], "wrong case"),
                (["cases", good, "stock", 1, "unchecked"], ["State::safe"], "unchecked duty"),
                (["cases", bad, "stock", 1, "trace", 1, "args"], [1], "ordinary trace"),
                (["cases", bad, "answer", 1, "model"], good, "certificate envelope"),
                (["cases", good, "answer", 1, "profile"], [], "certificate envelope"),
                (["cases", bad, "answer", 1, "result", "failure", *slot], False, "claim"),
                (["cases", good, "attempts", -1, "request"], "ab" * 32, "attempt for another request"),
                (["cases", good, "attempts", -1, "statement"], "other", "audit mismatch"),
                (["cases", bad, "attempts", -1, "audit"], {}, "invalid audit"),
                (["cases", good, "attempts", -1, "audit", "processes"], 0, "invalid audit"),
                (["cases", bad, "attempts", -1, "replay", "processes"], 0, "invalid replay"),
            ]:
                self.packets[kind] = target = deepcopy(self.fixtures[kind])
                for key in path[:-1]:
                    target = target[key]
                target[path[-1]] = value
                with self.subTest(kind=kind, path=path), self.assertRaisesRegex(ValueError, reason):
                    self.read(kind)

    def test_pattern_must_keep_the_selected_occurrence(self):
        bad = self.packets["pattern"]["cases"]["pattern_bad"]["answer"][1]["result"]
        bad["temporal"]["properties"][0]["position"] = bad["failure"]["propertyFalse"]["position"] = 3
        with self.assertRaisesRegex(ValueError, "temporal claim"):
            self.read("pattern")
        bad["temporal"]["properties"][0]["position"] = bad["failure"]["propertyFalse"]["position"] = 2
        bad["scope"]["omitted"] = [["properties", 2]]
        with self.assertRaisesRegex(ValueError, "temporal claim"):
            self.read("pattern")

    def test_optimized_import_refuses_before_display(self):
        for flags, env in [(["-OO"], os.environ), ([], dict(os.environ, PYTHONOPTIMIZE="2"))]:
            proc = subprocess.run([sys.executable, "-B", *flags, adapter.__file__],
                                  capture_output=True, text=True, env=env)
            self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                             (1, "", "flag profile checks require assertions\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)

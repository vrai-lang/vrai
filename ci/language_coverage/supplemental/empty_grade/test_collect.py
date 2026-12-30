"""Mutate the actual export and exercise the live F0030 non-examples."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest

import collect

CONTROLS = "formal/experimental/f0/frontend/v11/controls/empty_init/cases.spock"


class EmptyPair(unittest.TestCase):
    packet: dict

    def setUp(self):
        self.changed = deepcopy(self.packet)
        self.ok = self.changed["sides"]["empty_ok"]
        self.bad = self.changed["sides"]["empty_bad"]

    def reject(self, packet):
        with self.assertRaises(ValueError):
            collect.verify(json.dumps(packet), self.packet)

    def test_observed_pair(self):
        collect.verify(json.dumps(self.packet), self.packet)
        self.assertEqual(self.packet["diagnostic"], "expect.empty_init")
        self.assertEqual(set(self.packet["sides"]), {"empty_ok", "empty_bad"})
        requests = set()
        for model, calls in self.packet["sides"].items():
            requests.add(collect.check_side(model, calls))
            self.assertEqual(set(calls), set(collect.COMMANDS))
            self.assertIs(calls["graded"]["answer"]["test_grade"]["grade"]["matched"], model == "empty_bad")
        self.assertEqual(len(requests), 2)

    def test_pins_and_missing_sides(self):
        for field, value in [("revision", "f" * 40), ("revision", self.packet["revision"][:12]),
                             ("source", CONTROLS), ("imports", {CONTROLS: "a" * 64}),
                             ("sha256", "0" * 64), ("tools", {}), ("profile", []), ("flags", {})]:
            with self.subTest(field=field):
                self.reject(dict(self.packet, **{field: value}))
        for model in collect.MODELS:
            sides = deepcopy(self.packet["sides"])
            sides[model]["revision"] = "e" * 40
            self.reject(dict(self.packet, sides=sides))
            del sides[model]
            self.reject(dict(self.packet, sides=sides))

    def test_consistent_request_swap_and_duplicate(self):
        text = json.dumps(self.packet)
        a, b = [calls["graded"]["answer"]["test_grade"]["request"] for calls in (self.ok, self.bad)]
        for changed in (text.replace(a, b), text.replace(a, "swap").replace(b, a).replace("swap", b),
                        text.replace(b, "0" * 64)):
            with self.assertRaises(ValueError):
                collect.verify(changed, self.packet)

    def test_missing_audits_and_reverse_calls(self):
        for model in collect.MODELS:
            for label in ("graded", "graded_first", "raw_second"):
                changed = deepcopy(self.packet)
                del changed["sides"][model][label]
                self.reject(changed)
            calls = self.changed["sides"][model]
            for label in ("graded", "graded_first", "raw", "raw_second"):
                calls[label]["attempts"] = []
            with self.assertRaises(ValueError):
                collect.check_side(model, calls)
            self.reject(self.changed)

    def test_stale_inherited_positions_even_if_rewritten_together(self):
        text = json.dumps(self.packet)
        for old, new in [('"position": 2', '"position": 3'), ('["expect", 2]', '["expect", 3]')]:
            changed = json.loads(text.replace(old, new))
            self.reject(changed)
            for model, calls in changed["sides"].items():
                with self.assertRaises(ValueError):
                    collect.check_side(model, calls)

    def test_types_and_duplicate_keys(self):
        text = json.dumps(self.packet)
        for old, new in [('"generated": 0', '"generated": false'), ('"code": 0', '"code": false'),
                         ('"matched": true', '"matched": 1'), ('"position": 2', '"position": 2.0'),
                         ('"processes": 1', '"processes": true'), ('"slot": null', '"slot": 0, "slot": null'),
                         ('"distinct": 0', '"distinct": NaN')]:
            with self.subTest(new=new):
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    collect.verify(text.replace(old, new), self.packet)

    def test_wrong_initializer_and_state_audit(self):
        for label in ("graded", "graded_first"):
            self.bad[label]["attempts"][0]["audit"]["processes"] = 0
        for label in ("raw", "graded", "graded_first", "raw_second"):
            self.ok[label]["attempts"][-1]["audit"]["processes"] = 0
        for model, calls in self.changed["sides"].items():
            with self.assertRaises(ValueError):
                collect.check_side(model, calls)
        self.reject(self.changed)

    def test_excluded_and_fault_cannot_supply_a_zero(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "attempts.jsonl"
            for model, cause, count in [("excluded", "empty_init", 4), ("fault", "undefined", 0)]:
                with self.subTest(model=model):
                    normal = collect.run_check(CONTROLS, model, collect.ORDINARY, log)
                    report = normal["answer"]
                    self.assertEqual((report["outcome"]["cause"], report["generated"]), (cause, count))
                    response = collect.run_check(CONTROLS, model, collect.COMMANDS["graded"], log)
                    self.assertEqual(response["code"], 15)
                    self.assertNotIn("test_grade", response["answer"])
                    self.assertNotIn("empty-init", [a["route"] for a in response["attempts"]])
                    changed = deepcopy(self.packet)
                    bad = changed["sides"]["empty_bad"]
                    for label in ("ordinary", "ignored"):
                        bad[label]["answer"].update(outcome=report["outcome"], generated=count)
                    with self.assertRaises(ValueError):
                        collect.check_side("empty_bad", bad)
                    self.reject(changed)
                    # Forge even the typed zero and keep a bare refusal.
                    for label in ("ordinary", "ignored"):
                        bad[label]["answer"].update(generated=0, outcome=self.bad[label]["answer"]["outcome"])
                    for label in ("graded", "graded_first"):
                        bad[label]["answer"].pop("test_grade")
                        bad[label]["attempts"] = response["attempts"]
                    self.reject(changed)


if __name__ == "__main__":
    EmptyPair.packet = json.loads(Path(sys.argv.pop(1)).read_text())
    unittest.main()

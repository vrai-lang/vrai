"""Mutate a real collection without running Spock or Lean again."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

import collect


def receipt(side: dict) -> dict:
    return side["installed"]["report"]["result"]["receipt"]


class FairPast(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fresh = collect.read(raw)
        collect.verify(raw, pins, cls.fresh)

    def setUp(self):
        self.packet = deepcopy(self.fresh)
        self.good, self.bad = (self.packet["sides"][model] for model in collect.MODELS)

    def reject(self, packet: dict) -> None:
        # Refresh the byte hash so an uninteresting checksum failure cannot
        # stand in for checking a claim or its independently logged request.
        changed = json.dumps(packet).encode()
        with self.assertRaises(ValueError):
            collect.verify(changed, dict(pins, sha256=sha256(changed).hexdigest()), self.fresh)

    def test_wrong_packet_digest(self):
        with self.assertRaisesRegex(ValueError, "collection pins"):
            collect.verify(raw + b" ", pins, self.fresh)

    def test_missing_or_crossed_sides(self):
        for name in collect.MODELS:
            with self.subTest(model=name):
                changed = deepcopy(self.packet)
                del changed["sides"][name]
                self.reject(changed)
        self.packet["sides"]["history_ok"] = self.bad
        self.reject(self.packet)

    def test_crossed_revisions(self):
        other = ("a" if self.packet["revision"][0] != "a" else "b") * 40
        self.reject(dict(self.packet, revision=other))
        with self.assertRaises(ValueError):
            collect.verify(raw, dict(pins, revision=other), self.fresh)

    def test_source_imports_tools_and_profile(self):
        for key, value in (("sha256", "0" * 64), ("imports", {"extra": "1" * 64}),
                           ("profile", []), ("tools", {}), ("flags", {})):
            with self.subTest(field=key):
                self.reject(dict(self.packet, **{key: value}))

    def test_rewritten_and_duplicate_requests(self):
        first, second = receipt(self.good)["request"], receipt(self.bad)["request"]
        for ids in ((second, first), (first, first), (first, "a" * 64)):
            with self.subTest(ids=ids):
                for side, request in zip((self.good, self.bad), ids):
                    receipt(side)["request"] = side["attempt"]["request"] = request
                self.reject(self.packet)

    def test_swap_property_and_fairness_occurrences(self):
        duties = receipt(self.bad)["duties"]
        duties["property"], duties["written"][0] = duties["written"][0], duties["property"]
        duties["instances"][0]["clause"] = duties["written"][0]
        self.reject(self.packet)

    def test_drop_original_step_even_in_consistent_reports(self):
        self.bad["ordinary"]["report"]["trace"].pop(0)
        self.reject(self.packet)
        self.bad["installed"]["report"]["result"]["ordinary"]["trace"].pop(0)
        audit = receipt(self.bad)
        audit["prefix"].pop(0)
        audit["lasso"]["states"].pop(0)
        audit["at"] = 0
        self.reject(self.packet)

    def test_shifted_cut(self):
        receipt(self.bad)["at"] = 0
        self.reject(self.packet)

    def test_missing_or_false_continuation(self):
        audit = receipt(self.bad)
        del audit["lasso"]
        self.reject(self.packet)
        for loop in ({"states": audit["prefix"]}, {"states": audit["prefix"], "back": 0},
                     {"states": audit["prefix"] + [{"n": 1}], "back": None}):
            with self.subTest(loop=loop):
                audit["lasso"] = loop
                self.reject(self.packet)

    def test_audit_and_default_required_on_each_side(self):
        for model in collect.MODELS:
            for field in ("attempt", "default", "ordinary", "installed"):
                with self.subTest(model=model, field=field):
                    changed = deepcopy(self.packet)
                    del changed["sides"][model][field]
                    self.reject(changed)

    def test_json_types(self):
        audit = receipt(self.bad)
        for obj, field, value in (
            (self.good["ordinary"], "exit", False),
            (self.bad["installed"], "exit", True),
            (self.good["installed"]["report"], "experimental", 1),
            (self.good["attempt"], "audit", True),
            (audit, "at", True),
            (audit, "at", 1.0),
            (audit["prefix"][0], "n", False),
            (audit["lasso"]["states"][1], "n", 2.0),
            (audit["duties"]["property"], "index", False),
            (audit["duties"]["instances"][0], "strong", 0),
            (self.bad["ordinary"]["report"], "seconds", False),
        ):
            with self.subTest(field=field, value=value):
                old, obj[field] = obj[field], value
                self.reject(self.packet)
                obj[field] = old

    def test_duplicate_keys(self):
        duplicate = b'{"sides":{},' + raw.lstrip()[1:]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            collect.verify(duplicate, dict(pins, sha256=sha256(duplicate).hexdigest()), self.fresh)


if __name__ == "__main__":
    raw = Path(sys.argv.pop(1)).read_bytes()
    pins = collect.read(Path(sys.argv.pop(1)).read_bytes())
    unittest.main()

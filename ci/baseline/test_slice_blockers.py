"""Tool-free tests of the slice classifier, and of the committed reading against the committed strict run."""

import json
from pathlib import Path
import tempfile
import unittest

from inventory import InventoryError
import slice_blockers as sb

HERE = Path(__file__).resolve().parent
FACTS = HERE / "results/slice/current/facts.json"
ROWS = HERE / "results/strict/current/rows.jsonl"


def state(name: str = "p") -> dict:
    return {"State": [0, []]}


def only(**changes) -> dict:
    base = {"expect": None, "invariants": 1, "deadlock": False, "assumptions_only": False, "view": False,
            "terminal": False, "properties": []}
    base.update({k: 0 for k in sb.LISTED})
    base.update(changes)
    return base


def report(facts: dict, rows: Path = ROWS) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "facts.json"
        path.write_text(json.dumps(facts))
        sb.report(path, rows, Path(tmp) / "r.json", Path(tmp) / "r.md")
        return json.loads((Path(tmp) / "r.json").read_text())


class Classes(unittest.TestCase):
    def test_a_property_is_named_by_its_strongest_operator(self):
        leaf = state()
        cases = {
            "state": leaf, "always": {"Always": leaf}, "eventually": {"Always": {"Eventually": leaf}},
            "leads_to": {"Always": {"LeadsTo": [leaf, {"Eventually": leaf}]}},
            "step_formula": {"Always": {"Step": [1, []]}},
            "branching": {"Branch": {}}, "past": {"Always": {"Past": {}}},
            "probability": {"Probability": ["AtLeast", 1]},
            "all": {"All": [0, {}, {"Eventually": leaf}]},
        }
        got = {name: sb.property_class(f) for name, f in cases.items()}
        self.assertEqual(got, {"state": "state", "always": "always", "eventually": "eventually",
                               "leads_to": "leads_to", "step_formula": "step_formula", "branching": "branching",
                               "past": "past", "probability": "probability", "all": "eventually"})

    def test_an_unknown_temporal_variant_is_refused(self):
        with self.assertRaises(InventoryError):
            sb.property_class({"Sometimes": {}})

    def test_every_field_the_slice_reads_is_a_blocker(self):
        self.assertEqual(sb.blockers(only()), [])
        for change, expected in (({"expect": "property(..)"}, "expect set (any value, including ok)"),
                                 ({"expect": "ok"}, "expect set (any value, including ok)"),
                                 ({"invariants": 0}, "no invariants"),
                                 ({"deadlock": True}, "deadlock checking (deadlock = false absent)"),
                                 ({"assumptions": 2}, "assumptions"), ({"fairness": 1}, "fairness"),
                                 ({"view": True}, "view"), ({"terminal": True}, "terminal states"),
                                 ({"properties": ["leads_to", "leads_to"]}, "temporal property: leads_to")):
            self.assertEqual(sb.blockers(only(**change)), [expected], change)

    def test_the_cheapest_set_is_exhaustive_and_counts_only_fully_admitted_identities(self):
        blocked = [frozenset("a"), frozenset("ab"), frozenset("ab"), frozenset("c"), frozenset("bc")]
        self.assertEqual(sb.best_sets(blocked, ["a", "b", "c"], 1), (1, ["a"]))
        self.assertEqual(sb.best_sets(blocked, ["a", "b", "c"], 2), (3, ["a", "b"]))


class Committed(unittest.TestCase):
    def test_the_committed_reading_agrees_with_the_cli_and_reproduces(self):
        for snapshot, loaded, total in (("current", 287, 294), ("pinned", 182, 264)):
            facts_path = HERE / f"results/slice/{snapshot}/facts.json"
            facts = json.loads(facts_path.read_text())
            with tempfile.TemporaryDirectory() as tmp:
                sb.report(facts_path, HERE / f"results/strict/{snapshot}/rows.jsonl", Path(tmp) / "r.json",
                          Path(tmp) / "r.md")
                for name in ("report.json", "report.md"):
                    published = (HERE / f"results/slice/{snapshot}" / name).read_text()
                    self.assertEqual((Path(tmp) / name.replace("report", "r")).read_text(), published,
                                     f"{snapshot} {name}")
            self.assertEqual((sum(1 for f in facts["identities"] if f["loaded"]), len(facts["identities"])),
                             (loaded, total), snapshot)

    def test_no_host_path_is_published(self):
        for root in ("results/slice", "fixtures/strict"):
            for path in (HERE / root).rglob("*"):
                if path.is_file():
                    self.assertNotRegex(path.read_text(), r"/Users/|/private/|/var/folders|codex-fleet|delivery-v2",
                                        str(path))


class Guards(unittest.TestCase):
    def test_guard_agreement(self):
        # Erase the one reason a refused identity is out of the slice: the reading no longer agrees.
        facts = json.loads(FACTS.read_text())
        row = next(f for f in facts["identities"] if f["loaded"] and sb.blockers(f) == ["deadlock checking "
                   "(deadlock = false absent)"])
        row["deadlock"] = False
        with self.assertRaises(InventoryError) as raised:
            report(facts)
        self.assertIn("disagrees with the CLI", str(raised.exception))

    def test_guard_same_identities(self):
        facts = json.loads(FACTS.read_text())
        facts["identities"].pop()
        with self.assertRaises(InventoryError) as raised:
            report(facts)
        self.assertIn("other identities", str(raised.exception))


GUARDS = {"agreement", "same_identities"}


if __name__ == "__main__":
    unittest.main()

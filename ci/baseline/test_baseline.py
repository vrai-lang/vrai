"""Tool-free tests of the #586 inventory and row aggregation."""

from dataclasses import replace
import json
from pathlib import Path
import sys
import tempfile
import unittest

import inventory
from inventory import GraphFile, Identity, Inventory, InventoryError, Setting
import rows
from rows import Outcome, RowError, Verdict


def path(*names: str) -> dict:
    return {"kind": {"Path": {"segments": [{"text": n} for n in names]}}}


def seq(*items: dict) -> dict:
    return {"kind": {"Seq": list(items)}}


def setting(key: str, value: dict) -> dict:
    return {"Set": {"key": {"text": key}, "value": value}}


def model(name: str, entries: list[dict], base: str | None = None) -> dict:
    return {"Model": {"name": {"text": name}, "base": None if base is None else {"text": base},
                      "entries": entries}}


def graph(entry: str, items: list[dict], models: list[str], imports: tuple[str, ...] = ()) -> dict:
    uses = [{"Use": {"module": {"dirs": [], "file": {"text": m}}}} for m in imports]
    files = [{"path": entry, "module": Path(entry).stem, "ast": {"items": uses + items}}]
    files += [{"path": f"{m}.spock", "module": m, "ast": {"items": []}} for m in imports]
    return {"entry": entry, "files": files, "models": models}


BASE = model("fixed", [setting("init", path("S", "init")), setting("next", path("S", "next")),
                       setting("invariants", seq(path("S", "a"), path("S", "b"))),
                       {"Const": {"name": {"text": "N"}, "value": {"kind": {"Int": 3}}}}])
BUG = model("bug", [{"Const": {"name": {"text": "N"}, "value": {"kind": {"Int": 2}}}},
                    setting("invariants", seq(path("S", "c"))),
                    setting("properties", seq(path("S", "live")))], base="fixed")


class Identities(unittest.TestCase):
    def identities(self, g: dict, sources: dict[str, bytes]) -> list[Identity]:
        with tempfile.TemporaryDirectory() as tmp:
            for name, data in sources.items():
                (Path(tmp) / name).write_bytes(data)
            return inventory.identities_of(g, Path(tmp))

    def test_base_settings_are_replaced_in_place_and_requests_keep_order(self):
        fixed, bug = self.identities(graph("m.spock", [BASE, BUG], ["fixed", "bug"], ("lib",)),
                                     {"m.spock": b"m", "lib.spock": b"lib"})
        self.assertEqual(fixed.requests, ("invariants[0]:S::a", "invariants[1]:S::b"))
        self.assertEqual(bug.base_chain, ("fixed",))
        self.assertEqual([(s.name, s.value, s.origin) for s in bug.settings],
                         [("init", "S::init", "fixed"), ("next", "S::next", "fixed"),
                          ("invariants", "[S::c]", "bug"), ("N", "2", "bug"), ("properties", "[S::live]", "bug")])
        self.assertEqual(bug.requests, ("invariants[0]:S::c", "properties[0]:S::live"))
        self.assertEqual([(f.path, f.imports) for f in bug.graph], [("m.spock", ("lib",)), ("lib.spock", ())])

    def test_imported_bytes_change_the_source_digest(self):
        g = graph("m.spock", [BASE], ["fixed"], ("lib",))
        one, = self.identities(g, {"m.spock": b"m", "lib.spock": b"lib"})
        two, = self.identities(g, {"m.spock": b"m", "lib.spock": b"lib changed"})
        self.assertNotEqual(one.source_sha256, two.source_sha256)

    def test_cyclic_base_is_refused(self):
        loop = [model("a", [], base="b"), model("b", [], base="a")]
        with self.assertRaisesRegex(InventoryError, "cyclic"):
            self.identities(graph("m.spock", loop, ["a"]), {"m.spock": b"m"})

    def test_missing_base_is_refused(self):
        with self.assertRaisesRegex(InventoryError, "unknown model or base"):
            self.identities(graph("m.spock", [BUG], ["bug"]), {"m.spock": b"m"})


def snapshot(name: str, revision: str, identities: list[Identity]) -> Inventory:
    return Inventory(name, revision, "d" * 64, tuple(sorted({i.entry for i in identities})), tuple(identities))


def ident(entry: str, model_name: str, source: str, requests: tuple[str, ...] = ("invariants[0]:S::a",)) -> Identity:
    files = (GraphFile(entry, Path(entry).stem, source, ()),)
    settings = (Setting("Set", "invariants", "[S::a]", ("S::a",), model_name),)
    return Identity(entry, model_name, (), settings, requests, files, source)


PINNED = snapshot("pinned", "a" * 40, [ident("x.spock", "m", "1" * 64), ident("y.spock", "m", "2" * 64)])
CURRENT = snapshot("current", "b" * 40, [ident("x.spock", "m", "9" * 64), ident("y.spock", "m", "2" * 64),
                                         ident("z.spock", "m", "3" * 64)])


class Aggregation(unittest.TestCase):
    def test_every_identity_unrun_reconciles(self):
        result = rows.aggregate(PINNED, rows.unrun(PINNED))
        self.assertEqual(result["outcomes"], {"unrun": 2})
        self.assertEqual(result["requests"], {"unrun": 2})
        self.assertEqual(result["certified"], 0)

    def test_missing_row_fails(self):
        with self.assertRaisesRegex(RowError, "missing rows: \\['y.spock m'\\]"):
            rows.aggregate(PINNED, rows.unrun(PINNED)[:1])

    def test_duplicate_row_fails(self):
        some = rows.unrun(PINNED)
        with self.assertRaisesRegex(RowError, "duplicate rows"):
            rows.aggregate(PINNED, some + some[:1])

    def test_rows_of_another_snapshot_fail_even_with_unchanged_sources(self):
        # y.spock m has the same bytes in both snapshots. Its current row still cannot
        # complete the pinned accounting.
        current = {r.identity: r for r in rows.unrun(CURRENT)}
        mixed = [rows.unrun(PINNED)[0], current["y.spock m"]]
        with self.assertRaisesRegex(RowError, "belongs to snapshot current"):
            rows.aggregate(PINNED, mixed)

    def test_receipt_for_changed_sources_fails(self):
        stale = [replace(r, source_sha256="1" * 64) if r.identity == "x.spock m" else r
                 for r in rows.unrun(CURRENT)]
        with self.assertRaisesRegex(RowError, "other sources"):
            rows.aggregate(CURRENT, stale)

    def test_request_accounting_must_match(self):
        short = [replace(r, requests={}) if r.identity == "x.spock m" else r for r in rows.unrun(PINNED)]
        with self.assertRaisesRegex(RowError, "request accounting"):
            rows.aggregate(PINNED, short)

    def test_answers_are_counted_by_class_and_verdict(self):
        base = rows.unrun(PINNED)
        answered = [replace(base[0], outcome=Outcome.ENGINE_CERTIFICATE, verdict=Verdict.SAFE),
                    replace(base[1], outcome=Outcome.ORDINARY_RUST, verdict=Verdict.VIOLATION,
                            failing_request="invariants[0]:S::a")]
        result = rows.aggregate(PINNED, [rows.parse(r.to_json()) for r in answered])
        self.assertEqual(result["answers"], {"engine_certificate:safe": 1, "ordinary_rust:violation": 1})
        self.assertEqual(result["certified"], 1)


class Parsing(unittest.TestCase):
    def row(self, **change) -> dict:
        return {**rows.unrun(PINNED)[0].to_json(), **change}

    def test_answer_without_verdict_is_rejected(self):
        with self.assertRaisesRegex(RowError, "verdict"):
            rows.parse(self.row(outcome="proof_only"))

    def test_refusal_with_verdict_is_rejected(self):
        with self.assertRaisesRegex(RowError, "verdict"):
            rows.parse(self.row(outcome="unsupported", verdict="safe"))

    def test_violation_names_its_request(self):
        with self.assertRaisesRegex(RowError, "failing request"):
            rows.parse(self.row(outcome="ordinary_rust", verdict="violation"))

    def test_unknown_outcome_and_fields_are_rejected(self):
        with self.assertRaisesRegex(RowError, "malformed"):
            rows.parse(self.row(outcome="probably_safe"))
        with self.assertRaisesRegex(RowError, "fields differ"):
            rows.parse(self.row(extra=1))


class Changes(unittest.TestCase):
    def test_additions_removals_and_source_changes(self):
        result = inventory.changes(PINNED, CURRENT)
        self.assertEqual(result["added"], ["z.spock m"])
        self.assertEqual(result["removed"], [])
        self.assertEqual([c["identity"] for c in result["source_changed"]], ["x.spock m"])
        self.assertEqual(result["unchanged"], 1)

    def test_tampered_inventory_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "inv.json"
            data = PINNED.to_json()
            data["identities"][0]["model"] = "other"
            target.write_text(json.dumps(data))
            with self.assertRaisesRegex(InventoryError, "own digest"):
                inventory.load(target)

    def test_round_trip_keeps_the_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "inv.json"
            target.write_text(json.dumps(CURRENT.to_json()))
            self.assertEqual(inventory.load(target), CURRENT)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        sys.exit("needs Python 3.10 or later; set PYTHON")
    unittest.main()

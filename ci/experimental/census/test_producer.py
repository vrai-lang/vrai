"""Synthetic #606 producer and artifact test. No source classification."""

from dataclasses import asdict, replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from combine import decode, encode, header
from evidence import collect, plan, prefix, publish
from partition import population, sha256, sources
from test_census import example


def catalog() -> dict:
    return {
        "exact": {"base": "Matches the synthetic baseline"},
        "opportunities": {
            "ignore": "Additional matches over base by tolerating harmless declarations",
            "support": "Additional matches over base by supporting semantic declarations",
            "combined": "Additional matches over base with both extensions and maps",
            "maps-last": "Additional matches from maps after both declaration extensions",
        },
        "blockers": {"harmless": "Harmless extra declaration", "semantic": "Needs semantic support",
                     "maps": "Map support"},
        "limitations": ["Fixed test observations only. No corpus estimates."],
    }


def classify(snapshot: str, identity: dict, files: dict[str, bytes]) -> dict:
    if files != {"specs/a.spock": b"a", "specs/b.spock": b"b"}:
        raise ValueError("expected the synthetic entry and its import")
    # Canned decisions, including two all-blocker rows assigned to different shards.
    all_blockers = ["harmless", "maps", "semantic"]
    observations = {
        "current": {
            "a": (False, False, False, True, True, all_blockers),
            "b": (False, False, False, True, True, all_blockers),
            "c": (False, True, False, True, False, ["harmless"]),
            "d": (False, False, True, True, False, ["semantic"]),
            "e": (True, False, False, False, False, []),
            # The same known blocker as historical z, with no estimate here.
            "z": (None, None, None, None, None, ["maps"]),
        },
        "pinned": {
            "a": (True, False, False, False, False, []),
            "z": (False, False, False, True, True, ["maps"]),
        },
    }
    base, ignore, support, combined, marginal, blockers = observations[snapshot][identity["model"]]
    return {"exact": {"base": base}, "blockers": blockers,
            "opportunities": {"ignore": ignore, "support": support, "combined": combined, "maps-last": marginal}}


def aggregate(root: Path, count: int) -> Path:
    inventories, pins = example()
    current = inventories["current"]
    ids = tuple(replace(current.identities[0], model=model) for model in "abcdez")
    inventories["current"] = replace(current, identities=ids)
    pins["current"] = current.revision, inventories["current"].digest(), len(ids)
    group = population(inventories, pins)
    manifest = {"census.py": sha256(Path(__file__).read_bytes())}
    expected = header(group, "e" * 40, sha256(encode(manifest)), catalog())
    assignment = plan(group, expected, count)
    incoming = root / "incoming"
    incoming.mkdir(parents=True)
    for slot, keys in enumerate(assignment["slots"]):
        rows = []
        for key in keys:
            identity = group.identities[key]
            files = sources(identity, {"specs/a.spock": b"a", "specs/b.spock": b"b"})
            decision = classify(key[0], decode(encode(asdict(identity))), files)
            rows.append({**group.metadata(key), **decision})
        data = encode(dict(expected, identities=rows))
        folder = incoming / (prefix("321", "1", assignment) + f"{slot}-{sha256(data)}")
        folder.mkdir()
        (folder / "inventory.json").write_bytes(data)
    document, receipts = collect(incoming, group, expected, count, "321", "1")
    publish(root / "results", document, assignment, manifest, receipts)
    return root / "results"


class ProducerIntegration(unittest.TestCase):
    def test_full_blocker_sets_and_declared_marginals_survive_sharding(self):
        with TemporaryDirectory() as tmp:
            single = aggregate(Path(tmp) / "single", 1)
            split = aggregate(Path(tmp) / "split", 3)
            for name in ("inventory.json", "summary.json", "report.md"):
                self.assertEqual((single / name).read_bytes(), (split / name).read_bytes(), name)
            rows = decode((split / "inventory.json").read_bytes())["identities"]
            totals = decode((split / "summary.json").read_bytes())
            report = (split / "report.md").read_text()

        complete = ["harmless", "maps", "semantic"]
        self.assertEqual([(r["snapshot"], r["model"]) for r in rows if r["blockers"] == complete],
                         [("current", "a"), ("current", "b")])
        current = totals["current"]
        self.assertEqual(current["blockers"], {"harmless": 3, "maps": 3, "semantic": 3})
        self.assertCountEqual(current["blocker_sets"], [{"blockers": complete, "count": 2},
                                                       {"blockers": ["harmless"], "count": 1},
                                                       {"blockers": ["maps"], "count": 1},
                                                       {"blockers": ["semantic"], "count": 1}])
        self.assertIn("| harmless, maps, semantic | 2 |", report)
        self.assertEqual(current["exact"], {"base": {"true": 1, "false": 4, "unknown": 1,
                                                     "matches": [["specs/a.spock", "e"]]}})
        for measure, models in {"ignore": "c", "support": "d", "combined": "abcd", "maps-last": "ab"}.items():
            self.assertEqual(current["opportunities"][measure],
                             {"true": len(models), "false": 5 - len(models), "unknown": 1,
                              "matches": [["specs/a.spock", m] for m in models]})
        pinned = totals["pinned"]
        self.assertEqual(pinned["exact"]["base"]["matches"], [["specs/a.spock", "a"]])
        self.assertEqual(pinned["blocker_sets"], [{"blockers": ["maps"], "count": 1}])
        self.assertEqual(pinned["opportunities"]["maps-last"]["matches"], [["specs/a.spock", "z"]])

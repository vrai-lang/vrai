"""Fixture-only controls for the census transport."""

from dataclasses import replace
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from partition import Identity, Inventory, canonical, hosted, population, sha256, sources
from inventory import GraphFile, InventoryError


def example() -> tuple[dict, dict]:
    graph = (GraphFile("specs/a.spock", "a", sha256(b"a"), ("b",)),
             GraphFile("specs/b.spock", "b", sha256(b"b"), ()))
    source = sha256(canonical([[f.path, f.sha256] for f in graph]))
    ids = tuple(Identity(graph[0].path, m, (), (), (), graph, source) for m in ["z", "a", "b"])
    inventories = {"current": Inventory("current", "a" * 40, "d" * 64, (), ids),
                   "pinned": Inventory("pinned", "b" * 40, "c" * 64, (), ids[:2])}
    return inventories, {n: (v.revision, v.digest(), len(v.identities)) for n, v in inventories.items()}


class Partition(unittest.TestCase):
    def test_no_runner_or_self_hosted_denied(self):
        for env in [{}, dict(GITHUB_ACTIONS="true", RUNNER_OS="Linux", RUNNER_ENVIRONMENT="self-hosted")]:
            with patch.dict(os.environ, env, clear=True), self.assertRaises(InventoryError):
                hosted()

    def test_classifier_must_match_the_whole_committed_directory(self):
        from runner import verify_tree

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            committed = {"census.py": b"# fixture", "inputs/rules": b"fixture"}
            with self.assertRaisesRegex(InventoryError, "missing #606"):
                verify_tree(root, {})
            (root / "inputs").mkdir()
            for name, data in committed.items():
                (root / name).write_bytes(data)
            self.assertEqual(verify_tree(root, committed), {k: sha256(v) for k, v in committed.items()})
            extra = root / "untracked.py"
            extra.touch()
            with self.assertRaisesRegex(InventoryError, "untracked"):
                verify_tree(root, committed)
            extra.unlink()
            rules = root / "inputs/rules"
            rules.write_bytes(b"altered")
            with self.assertRaisesRegex(InventoryError, "modified"):
                verify_tree(root, committed)
            rules.unlink()
            with self.assertRaisesRegex(InventoryError, "incomplete"):
                verify_tree(root, committed)
            rules.symlink_to(root / "census.py")
            with self.assertRaisesRegex(InventoryError, "link"):
                verify_tree(root, committed)

    def test_each_snapshot_model_pair_assigned_once_independent_of_input_order(self):
        inv, pins = example()
        group = population(inv, pins)
        for count in (1, 2, 3, 5):
            slots = group.slots(count)
            self.assertEqual(slots, population(dict(reversed(list(inv.items()))), pins).slots(count))
            self.assertCountEqual([key for slot in slots for key in slot], list(group.identities))
            self.assertLessEqual(max(map(len, slots)) - min(map(len, slots)), 1)
        for count in [0, -1, 6, True]:
            with self.assertRaises(InventoryError):
                group.slots(count)

    def test_stale_missing_and_duplicate_inputs_are_invalid(self):
        inv, pins = example()
        with self.assertRaises(InventoryError):
            population({"current": inv["current"]}, pins)
        inv["current"] = replace(inv["current"], identities=inv["current"].identities[:1] * 3)
        with self.assertRaisesRegex(InventoryError, "differs from freeze"):
            population(inv, pins)
        pins["current"] = inv["current"].revision, inv["current"].digest(), 3
        with self.assertRaisesRegex(InventoryError, "duplicate frozen"):
            population(inv, pins)

    def test_all_imported_bytes_must_match(self):
        identity = example()[0]["current"].identities[0]
        files = {"specs/a.spock": b"a", "specs/b.spock": b"b"}
        self.assertEqual(sources(identity, files), files)
        for wrong in [{"specs/a.spock": b"a"}, dict(files, extra=b""), {**files, "specs/b.spock": b"wrong"}]:
            with self.assertRaises(InventoryError):
                sources(identity, wrong)


class Aggregation(unittest.TestCase):
    def setUp(self):
        from combine import header

        self.group = population(*example())
        catalog = {"exact": {"rule": "Static rule"}, "opportunities": {"extra": "Additional matches"},
                   "blockers": {"a": "First", "b": "Second"}, "limitations": ["Synthetic observations only."]}
        self.header = header(self.group, "e" * 40, "f" * 64, catalog)
        # Fixed observations deliberately include unknowns and simultaneous blockers.
        self.rows = [dict(self.group.metadata(key), exact={"rule": exact}, opportunities={"extra": opportunity},
                          blockers=blockers)
                     for key, (exact, opportunity, blockers) in zip(sorted(self.group.identities), [
                         (True, False, []), (False, True, ["a", "b"]), (None, True, ["a"]),
                         (None, None, []), (False, False, ["b"])], strict=True)]

    def parts(self, count):
        from copy import deepcopy
        return {i: deepcopy(dict(self.header, identities=self.rows[i::count])) for i in range(count)}

    def test_same_bytes_and_tallies_across_different_shard_counts(self):
        from combine import combine, decode, encode, summarize
        full = combine(self.group, self.header, 1, self.parts(1))
        for count in (2, 3, 5):
            shuffled = dict(reversed(list(self.parts(count).items())))
            self.assertEqual(encode(full), encode(combine(self.group, self.header, count, shuffled)))
        self.assertEqual(decode(encode(full)), full)
        summary = summarize(full)
        current = summary["current"]
        self.assertEqual(current["exact"]["rule"], {"true": 1, "false": 1, "unknown": 1,
                                                    "matches": [["specs/a.spock", "a"]]})
        self.assertEqual(current["opportunities"]["extra"]["true"], 2)
        self.assertEqual(summary["pinned"]["exact"]["rule"]["true"], 0)
        self.assertEqual(summary["pinned"]["opportunities"]["extra"]["unknown"], 1)
        self.assertEqual(current["blockers"], {"a": 2, "b": 1})
        self.assertEqual(current["blocker_sets"], [{"blockers": ["a"], "count": 1},
                                                    {"blockers": ["a", "b"], "count": 1}])

    def test_no_aggregate_for_wrong_or_incomplete_partition(self):
        from combine import combine
        parts = self.parts(2)
        for invalid in [{0: parts[0]}, {**parts, 2: parts[0]}, {1: parts[0], 0: parts[1]}]:
            with self.assertRaises(InventoryError):
                combine(self.group, self.header, 2, invalid)
        for mutate in [lambda p: p.update(classifier_sha256="a" * 64),
                       lambda p: p["catalog"]["exact"].update(rule="Changed"),
                       lambda p: p["identities"].pop(),
                       lambda p: p["identities"].append(self.rows[0]),
                       lambda p: p["identities"].__setitem__(0, self.rows[2])]:
            parts = self.parts(2)
            mutate(parts[0])
            with self.assertRaises(InventoryError):
                combine(self.group, self.header, 2, parts)

    def test_invalid_decisions_cannot_change_the_denominator(self):
        from combine import combine, decode
        for change in [dict(snapshot="pinned"), dict(source_sha256="0" * 64), dict(exact={"rule": 1}),
                       dict(opportunities={}), dict(blockers=["a", "a"]), dict(blockers=["other"]),
                       dict(extra="field")]:
            parts = self.parts(2)
            parts[0]["identities"][0].update(change)
            with self.assertRaises(InventoryError):
                combine(self.group, self.header, 2, parts)
        with self.assertRaises(InventoryError):
            decode(b'{"a":1,"a":2}\n')
        with self.assertRaises(InventoryError):
            decode(b'{"a":NaN}\n')

    def test_measures_cannot_be_both_estimates_and_exact(self):
        from combine import header
        catalog = self.header["catalog"]
        for change in [dict(opportunities=catalog["exact"]), dict(limitations=[]),
                       dict(limitations=["on /home/runner/private"]), dict(limitations=["path=/Users/local/file"]),
                       dict(limitations=["source (~/work/file)"])]:
            with self.assertRaises(InventoryError):
                header(self.group, "e" * 40, "f" * 64, dict(catalog, **change))

    def artifacts(self, root):
        from combine import encode
        from evidence import plan, prefix
        self.manifest = {"example.py": "d" * 64}
        self.header["classifier_sha256"] = sha256(encode(self.manifest))
        assignment = plan(self.group, self.header, 2)
        for slot, part in self.parts(2).items():
            data = encode(part)
            folder = root / (prefix("123", "1", assignment) + f"{slot}-{sha256(data)}")
            folder.mkdir()
            (folder / "inventory.json").write_bytes(data)
        return assignment

    def test_reject_missing_changed_duplicate_and_foreign_artifacts(self):
        from evidence import collect
        from shutil import copytree
        for fault in ("missing", "changed", "extra", "duplicate", "run", "attempt", "plan"):
            with self.subTest(fault=fault), TemporaryDirectory() as tmp:
                root = Path(tmp)
                self.artifacts(root)
                folder = sorted(root.iterdir())[0]
                if fault == "missing":
                    from shutil import rmtree
                    rmtree(folder)
                if fault == "changed":
                    (folder / "inventory.json").write_bytes(b"{}\n")
                if fault == "extra":
                    (folder / "unexpected").touch()
                if fault == "duplicate":
                    copytree(folder, root / (folder.name[:-64] + "f" * 64))
                with self.assertRaises(InventoryError):
                    collect(root, self.group, self.header, 3 if fault == "plan" else 2,
                            "456" if fault == "run" else "123", "2" if fault == "attempt" else "1")

    def test_publish_complete_report_and_verifiable_digests(self):
        from combine import decode
        from evidence import collect, publish
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            assignment = self.artifacts(root)
            document, receipts = collect(root, self.group, self.header, 2, "123", "1")
            out = root / "results"
            publish(out, document, assignment, self.manifest, receipts)
            report = (out / "report.md").read_text()
            self.assertEqual(report.count("### Exact eligibility"), 2)
            self.assertEqual(report.count("### Estimated opportunities"), 2)
            self.assertIn("Synthetic observations only.", report)
            self.assertEqual(decode((out / "inventory.json").read_bytes())["identities"], self.rows)
            sums = (out / "SHA256SUMS").read_text().splitlines()
            self.assertEqual(len(sums), 6)
            for line in sums:
                digest, name = line.split()
                self.assertEqual(sha256((out / name).read_bytes()), digest)

    def test_inclusive_estimates_use_b0_membership_in_the_same_snapshot(self):
        from combine import combine, decode
        from evidence import plan, publish

        self.header["catalog"]["exact"] = {"b0": "Static rule"}
        for row in self.rows:
            row["exact"] = {"b0": row["model"] == "a"}
            row["opportunities"] = {"extra": row["model"] in ("a", "b")}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.artifacts(root)
            document = combine(self.group, self.header, 2, self.parts(2))
            assignment = plan(self.group, self.header, 2)
            def write(folder):
                publish(folder, document, assignment, self.manifest, {}, harmless={"a"}, producer_revision="1" * 40)
            out = root / "results"
            write(out)
            summary = decode((out / "summary.json").read_bytes())
            current = summary["current"]["opportunities"]["extra"]
            self.assertEqual(current["true"], 2)
            self.assertEqual(current["additional_over_b0"], [["specs/a.spock", "b"]])
            self.assertEqual(summary["pinned"]["opportunities"]["extra"]["additional_over_b0"], [])
            self.assertIn("| extra | 2 | 1 |", (out / "report.md").read_text())
            for invalid in (None, False):
                document["identities"][0]["opportunities"]["extra"] = invalid
                with self.assertRaisesRegex(InventoryError, "inclusive B0"):
                    write(root / "invalid")

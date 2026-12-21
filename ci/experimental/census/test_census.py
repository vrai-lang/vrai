"""Fixture-only controls for the census transport."""

from dataclasses import replace
import os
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

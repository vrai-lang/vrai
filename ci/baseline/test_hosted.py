"""Tool-free contracts for #607. No installation or corpus execution."""

import unittest

from hosted_plan import cohorts, plan, schedule
from inventory import InventoryError


class Planning(unittest.TestCase):
    def test_frozen_populations_assigned_exactly_once(self):
        groups = cohorts()
        manifest = plan(groups, 12)
        expected = [(name, i.key) for name, group in groups.items() for i in group.inventory.identities]
        self.assertEqual(len(expected), 558)
        self.assertCountEqual([tuple(key) for shard in manifest["shards"] for key in shard], expected)
        self.assertEqual(len(manifest["shards"]), 12)
        self.assertTrue(all(manifest["shards"]))

    def test_measured_long_runs_are_split_and_excessive_plans_refused(self):
        costs = {("current", str(i)): seconds for i, seconds in enumerate([3000, 10, 2900, 80])}
        self.assertEqual([sum(costs[k] for k in s) for s in schedule(costs, 2)], [3000, 2990])
        for count in [0, 5, 65]:
            with self.assertRaises(InventoryError):
                schedule(costs, count)
        with self.assertRaisesRegex(InventoryError, "increase shard count"):
            schedule({("current", str(i)): 2400 for i in range(4)}, 1)

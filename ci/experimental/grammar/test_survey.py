from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest

from survey import Probe, inventory, parallel


class SurveyTests(unittest.TestCase):
    def test_two_workers_preserve_every_assignment_in_inventory_order(self):
        probes = [Probe(str(n), str(n).encode()) for n in range(108)]
        barrier = Barrier(2, timeout=5)

        def action(probe: Probe) -> bytes:
            if probe.name in ("0", "1"):
                barrier.wait()
            return probe.data

        actual = parallel(probes, 2, action)
        self.assertEqual(list(actual.items()), [(p.name, p.data) for p in probes])

    def test_exceptions_cannot_be_scored_as_refusals(self):
        def fail(probe: Probe) -> bytes:
            if probe.name == "b":
                raise TimeoutError("export timeout")
            return probe.data

        with self.assertRaises(TimeoutError):
            parallel([Probe("a", b"a"), Probe("b", b"b")], 2, fail)

    def test_reject_duplicate_assignments_and_unbounded_workers(self):
        p = Probe("same", b"value")
        for probes, workers in [([p, p], 2), ([], 1), ([p], 0), ([p], 3)]:
            with self.subTest(workers=workers), self.assertRaises(ValueError):
                parallel(probes, workers, lambda probe: probe.name)

    def test_unpinned_inventory_rejected(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            table = root / "inventory.tsv"
            table.write_text("probe\tsource_sha256\n")
            with self.assertRaisesRegex(ValueError, "inventory"):
                inventory(table, root)

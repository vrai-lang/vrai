"""The kernel may report axioms even on a failed proof. Audit before scoring."""
import unittest

import chunks


def report(name: str) -> str:
    return f"'F0029.Indexed.Sample.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"


class Acceptance(unittest.TestCase):
    def test_requires_both_cover_and_safety(self):
        good = report('covered') + report('verified')
        chunks.audit(good, ['covered', 'verified'])
        for bad in [report('verified'), report('covered'), good + report('covered'),
                    good.replace("Quot.sound", "sorryAx"), good.replace("propext", "trustMe")]:
            with self.assertRaises(ValueError):
                chunks.audit(bad, ['covered', 'verified'])

    def test_local_control_cannot_replace_a_proof(self):
        local = report('part0') + report('part1')
        with self.assertRaises(ValueError):
            chunks.audit(local, ['covered', 'verified'])
        with self.assertRaises(ValueError):
            chunks.audit(local, ['part0', 'part1', 'part2'])
        chunks.audit(local, ['part0', 'part1'])

    def test_accepts_explicit_axiom_free_report(self):
        chunks.audit("'F0029.Indexed.Sample.part0' does not depend on any axioms\n", ["part0"])

    def test_aggregate_budget_includes_monitor(self):
        self.assertIsNone(chunks.stop(6 * 1024**2, 1024, 20))
        self.assertEqual(chunks.stop(7 * 1024**2 - 1, 1024, 20), "memory")

    def test_deadline_censors_even_a_small_process(self):
        self.assertEqual(chunks.stop(1024, 512, 90.01), "timeout")
        self.assertEqual(chunks.stop(7 * 1024**2, 512, 90.01), "memory")


if __name__ == '__main__':
    unittest.main()

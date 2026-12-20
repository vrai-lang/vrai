"""Mutation checks on real DriverUniversal and finite search output."""

from pathlib import Path
import sys
import unittest

from driver import decode
from generator.acceptance import check_pair


class BarrierPair(unittest.TestCase):
    safe: Path
    mutant: Path

    def setUp(self) -> None:
        self.subject = decode((self.safe / "claim.json").read_bytes())
        self.artifact = decode((self.mutant / "candidate.json").read_bytes())
        check_pair(self.subject, self.artifact)

    def test_scope(self) -> None:
        goals = self.subject["invariants"]
        for change in [dict(anchor=1), dict(deadlock=False), dict(generated=1),
                       dict(invariants=goals[:-1]), dict(invariants=goals[::-1])]:
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "wrong barrier family"):
                check_pair(self.subject | change, self.artifact)

    def test_no_closure_credit(self) -> None:
        states = self.artifact["evidence"]["failure"]["trace"]
        with self.assertRaisesRegex(ValueError, "expected a mutant violation"):
            check_pair(self.subject, self.artifact | dict(evidence=dict(closure=dict(states=states))))

    def test_occurrence(self) -> None:
        invariant = self.artifact["evidence"]["failure"]["reason"]["invariant"]
        for key, value in [("owner", "Other"), ("member", "strengthening"),
                           ("occurrence", 1), ("slot", 1), ("slot", False)]:
            previous = invariant[key]
            invariant[key] = value
            with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, "wrong barrier failure"):
                check_pair(self.subject, self.artifact)
            invariant[key] = previous

    def test_missing_transition(self) -> None:
        self.artifact["evidence"]["failure"]["trace"].pop(1)
        with self.assertRaisesRegex(ValueError, "six-state"):
            check_pair(self.subject, self.artifact)


if __name__ == "__main__":
    BarrierPair.safe = Path(sys.argv.pop(1))
    BarrierPair.mutant = Path(sys.argv.pop(1))
    unittest.main()

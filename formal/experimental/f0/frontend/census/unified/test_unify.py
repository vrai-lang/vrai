"""Accounting controls using the reviewed input and finite replay records."""
from unittest import TestCase

from unify import FINITE, HERE, combine, key, read


class Consistency(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {key(r): r for r in read(HERE.parent / "integrated/integrated.tsv")}
        cls.jobs = {key(r): r for r in read(FINITE / "results.tsv")}

    def pair(self, path, model):
        identity = ("spock/" + path + ".spock", model)
        return self.rows[identity], self.jobs[identity]

    def test_conflicting_refutation_blocks_both_proof_kinds(self):
        for name, model in [("hour_clock", "hc"), ("fair_recovery", "plant")]:
            row, job = self.pair("specs/" + name, model)
            with self.assertRaisesRegex(ValueError, "safety conflict"):
                combine(row, dict(job, outcome="violation"))

    def test_conflicting_closure_blocks_independent_trace(self):
        row, job = self.pair("examples/stock_ledger", "lost_unit")
        with self.assertRaisesRegex(ValueError, "safety conflict"):
            combine(row, dict(job, outcome="safe"))

    def test_missing_crossed_failed_and_altered_jobs(self):
        row, job = self.pair("specs/hour_clock", "live")
        for bad in (None, dict(job, model="hc"), dict(job, outcome="failed"),
                    dict(job, excluded="-"), dict(job, scope="full")):
            with self.assertRaises(ValueError):
                combine(row, bad)

    def test_two_replays_count_once_and_expect_is_not_a_verdict(self):
        row, job = self.pair("examples/stock_ledger", "lost_unit")
        result = combine(row, job)
        self.assertEqual(result["overlap"], "two replays")
        self.assertEqual(result["distinct_canonical_outcome"], "violation")
        unknown = combine(dict(row, result="unresolved"), dict(job, outcome="resource"))
        self.assertEqual(unknown["distinct_canonical_outcome"], "-")

    def test_projected_overlap_never_answers_temporal_request(self):
        result = combine(*self.pair("specs/hour_clock", "live"))
        self.assertEqual(result["temporal_request"], "excluded")
        self.assertEqual(result["finite_closure_outcome"], "projected safe")
        self.assertEqual(result["overlap"], "canonical+closure")
        self.assertEqual(result["distinct_canonical_outcome"], "safe")

    def test_elaboration_alone_does_not_count_as_canonical(self):
        result = combine(*self.pair("specs/fair_recovery", "plant"))
        self.assertEqual(result["induction_outcome"], "elaboration-only")
        self.assertEqual(result["distinct_canonical_outcome"], "-")

"""Accounting controls using the reviewed input and finite replay records."""
from unittest import TestCase

from join import merge
from unify import FINITE, HERE, combine, key, read


class Consistency(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {key(r): r for r in read(HERE.parent / "integrated/integrated.tsv")}
        cls.jobs = {key(r): r for r in read(FINITE / "match.tsv")}

    def pair(self, path, model):
        identity = ("spock/" + path + ".spock", model)
        row = self.rows[identity]
        if row["proof_input"] == "dispatch":
            row = dict(row, proof_input="v2-dispatch")
        return row, self.jobs[identity]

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

    def test_requires_v2_tag_for_promotion(self):
        row, job = self.pair("specs/fair_recovery", "plant")
        with self.assertRaises(ValueError):
            combine(dict(row, proof_input="dispatch"), job)
        result = combine(row, dict(job, outcome="unsupported"))
        self.assertEqual(result["induction_outcome"], "canonical")
        self.assertEqual(result["distinct_canonical_outcome"], "safe")

    def test_context_evidence_preserves_pending_refinement(self):
        row = self.rows["spock/specs/pcr_stages.spock", "five"]
        pending = "refines@4:target:State::map"
        source = dict(row, phase="new", excluded="-", pending=pending, starts="1",
                      extraction="unsupported", v2="frame: model entry", why="-")
        job = dict(row, outcome="context safe", ms="100")
        result = merge(row, source, job)
        self.assertEqual(result["exclusions"], pending)
        self.assertEqual(result["safety_scope"], "projected")
        self.assertEqual(result["context_only"], "context safe")
        self.assertEqual(result["distinct_canonical_outcome"], "-")
        with self.assertRaises(ValueError):
            merge(row, source, dict(job, outcome="safe"))

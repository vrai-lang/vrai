from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from reconcile import audit, check_change, reconcile
from unify import FINITE, HERE, key, read


class CanonicalAccounting(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {key(r): r for r in read(HERE / "unified.tsv")}
        cls.induction = {key(r): r for r in read(HERE.parent / "induction/induction.tsv")}
        cls.finite = {key(r): r for r in read(FINITE / "canonical.tsv")}

    def inputs(self, path, name):
        k = ("spock/" + path + ".spock", name)
        return self.rows[k], self.induction[k], self.finite[k]

    def test_only_opt_in_resource_replays_may_add_verdicts(self):
        _, _, old = self.inputs("specs/ddmin", "ddmin_protocol_singleton")
        gain = dict(old, outcome="safe", claim="Safe", states="1")
        with self.assertRaisesRegex(ValueError, "finite claim drift"):
            check_change(old, gain, False)
        check_change(old, gain, True)
        for old in [self.inputs("specs/barriers", "six")[2],
                    self.inputs("examples/order_pipeline", "validated_orders")[2],
                    self.inputs("examples/stock_ledger", "lost_unit")[2]]:
            with self.assertRaisesRegex(ValueError, "finite claim drift"):
                check_change(old, dict(old, outcome="safe", claim="Safe"), True)

    def test_conflicts_stop_publication(self):
        for model in ["hc", "live"]:
            row, induction, job = self.inputs("specs/hour_clock", model)
            with self.assertRaisesRegex(ValueError, "safety conflict"):
                reconcile(row, induction, dict(job, claim="Violation", outcome="violation"))
        row, induction, job = self.inputs("examples/stock_ledger", "lost_unit")
        for claim in ["Safe", "TableResult"]:
            with self.assertRaisesRegex(ValueError, "safety conflict"):
                reconcile(row, induction, dict(job, claim=claim, outcome="safe"))

    def test_refinements_are_pending_even_on_a_table_proof(self):
        row, induction, job = self.inputs("specs/peterson", "two_procs")
        result = reconcile(row, induction, job)
        self.assertEqual(result["table_result_outcome"], "-")
        self.assertIn("State::as_lock", result["pending_refinements"])
        self.assertEqual(result["distinct_graph_bound_outcome"], "safe")
        self.assertEqual(result["finite_closure_outcome"], "projected safe")
        self.assertEqual(result["distinct_canonical_outcome"], "safe")
        for bad in (None, dict(job, pending="-"), dict(job, excluded="-"), dict(job, scope="full"),
                    dict(job, outcome="failed"), dict(job, model="crossed"), dict(job, audit_ms="-")):
            with self.assertRaises(ValueError):
                reconcile(row, induction, bad)

    def test_prior_context_and_expect_are_never_promoted(self):
        for path, name in [("specs/pcr_stages", "five"), ("specs/history_ghost_map", "stale")]:
            row, induction, job = self.inputs(path, name)
            result = reconcile(dict(row, context_only="context safe"), induction,
                               dict(job, claim="-", outcome="resource"))
            self.assertEqual(result["distinct_canonical_outcome"], "-")
            self.assertEqual(result["distinct_graph_bound_outcome"], "-")
        with self.assertRaises(ValueError):
            reconcile(row, induction, dict(job, claim="context safe"))

    def test_refusal_and_missing_starts_cannot_be_interchanged(self):
        row, induction, job = self.inputs("specs/barriers", "six")
        self.assertEqual(reconcile(row, induction, job)["distinct_graph_bound_outcome"], "-")
        with self.assertRaises(ValueError):
            reconcile(row, dict(induction, canonical_starts="1"), job)
        row, induction, job = self.inputs("specs/hour_clock", "live")
        with self.assertRaises(ValueError):
            reconcile(row, dict(induction, canonical_starts="11"), job)

    def test_audit_rejects_nonstandard_axioms_and_legacy_imports(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Audit.log"
            for ax, banned in [("sorryAx", 0), ("propext", 1)]:
                path.write_text(f"Job.composed: [{ax}]\nJob.composed: 3 constants (0 banned), "
                                f"4 imports ({banned} banned)\n")
                with self.assertRaises(ValueError):
                    audit(path, ["Job.composed"])

    def test_entire_cohort_by_identity(self):
        results = [reconcile(r, self.induction.get(k), self.finite.get(k)) for k,r in self.rows.items()]
        self.assertEqual(len(results), 294)
        self.assertEqual(Counter(r["overlap"] for r in results),
                         {"canonical+closure": 23, "two replays": 1, "-": 270})
        self.assertEqual(Counter(r["safety_scope"] for r in results
                                 if r["distinct_canonical_outcome"] != "-"),
                         {"full": 12, "projected": 35})
        self.assertEqual(Counter(r["table_result_outcome"] for r in results),
                         {"-": 294})
        self.assertEqual(Counter(r["distinct_canonical_outcome"] for r in results),
                         {"safe": 42, "violation": 5, "-": 247})
        self.assertEqual(Counter(r["distinct_graph_bound_outcome"] for r in results),
                         {"safe": 42, "violation": 5, "-": 247})

    def test_relabelled_table_witness_fails_closed(self):
        from reconcile import check_witness
        _, _, job = self.inputs("specs/lock", "two_procs")
        witness = dict(policy="expanded-match-table/1", failure=None,
                       states=list(range(int(job["states"]))), omitted=[])
        with self.assertRaisesRegex(ValueError, "unknown witness"):
            check_witness(dict(job, claim="Safe"), witness)

    def test_table_family_is_retired(self):
        row, induction, job = self.inputs("specs/lock", "two_procs")
        with self.assertRaisesRegex(ValueError, "invalid finite claim"):
            reconcile(row, induction, dict(job, claim="TableResult"))

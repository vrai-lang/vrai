"""Excluded-successor evidence for the boundary/beyond pilot pair."""
from copy import deepcopy
import unittest

from validate import evaluate, read_evidence


class ExcludedScope(unittest.TestCase):
    def setUp(self):
        self.data = read_evidence()
        case = self.data["cases"]["constraint.edge"][1]
        self.stock = case["stock"][1]["trace"]
        status = "refuted-at-excluded-successor"
        claim = "ExcludedStatementV11.Claim"
        attempt = case["attempts"][0]
        attempt.update(status=status, statement=claim, reason="-", route="excluded_successor", audit=1, replay=1)
        case["attempts"] = [attempt]
        self.proof = dict(trace=[dict(n=i) for i in range(4)], constraints=[["constraints", 2]], invariant=0)
        self.receipt_proof = deepcopy(self.proof)
        self.result = dict(
            status=status, engine="finite", semantics="v1.1", states=4,
            failure=dict(excludedInvariant=dict(index=0)), excluded_successor=self.proof,
            scope=dict(constraints=[["constraints", 2]], omitted=[], pending=[]),
            receipt=dict(request=attempt["request"], statement=claim, excluded_successor=self.receipt_proof))
        case["answer"][0] = 1
        case["answer"][1]["result"] = self.result

    def test_matching_pair(self):
        self.assertEqual(evaluate(self.data)["constraint.edge"][0], "checked")

    def assert_rejected_by_corpus(self):
        # The corpus judge raises with the offending result as its diagnostic.
        with self.assertRaises(AssertionError) as rejected:
            evaluate(self.data)
        self.assertEqual(rejected.exception.args, (self.result,))

    def test_receipt_only_invariant_mismatch(self):
        self.receipt_proof["invariant"] = 1
        self.assert_rejected_by_corpus()

    def test_failure_only_index_mismatch(self):
        self.result["failure"]["excludedInvariant"]["index"] = 1
        self.assert_rejected_by_corpus()

    def test_proof_slot_disagrees_with_scope(self):
        for proof in (self.proof, self.receipt_proof):
            proof["constraints"][0][1] = 3
        self.assert_rejected_by_corpus()

    def test_matching_slots_still_require_constraints_at_two(self):
        for block in (self.proof, self.receipt_proof, self.result["scope"]):
            block["constraints"][0][1] = 3
        with self.assertRaisesRegex(ValueError, "wrong scope"):
            evaluate(self.data)

    def test_proof_traces_must_preserve_the_rust_integer(self):
        for value in (True, 1.0):
            with self.subTest(value=value):
                for proof in (self.proof, self.receipt_proof):
                    proof["trace"][1]["n"] = value
                self.assertIs(type(self.stock[1]["state"]["n"]), int)
                self.assertEqual(self.stock[1]["state"]["n"], 1)
                with self.assertRaisesRegex(ValueError, "wrong excluded edge or invariant"):
                    verdict = evaluate(self.data)["constraint.edge"]
                    self.fail(f"Proof state {value!r} matched Rust integer 1: {verdict}")


if __name__ == "__main__":
    unittest.main()

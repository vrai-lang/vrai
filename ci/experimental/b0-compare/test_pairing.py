"""Controls for the pairing logic: it must accept agreement and name each kind of disagreement."""
import copy
import unittest

from pairing import pair

REPORT = dict(verdict="certified", claim=dict(contract="vrai.b0-source/1", input="a" * 64, model="m",
                                              result=dict(kind="closure", entries=2)))
REF = dict(status="certified", wall_s=1.0, peak_bytes=2, claim=dict(input="a" * 64, model="m",
                                                                    result=dict(kind="closure", entries=2)))


class Pairing(unittest.TestCase):
    def test_agreement(self) -> None:
        row = pair(REPORT, 0, REF, 1.0, 2, 3)
        self.assertIsNone(row["disagreement"])
        self.assertEqual((row["source_verdict"], row["legacy_verdict"]), ("certified", "certified"))

    def test_result_difference_is_a_disagreement(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["result"]["entries"] = 3
        self.assertEqual(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"], "result differs")

    def test_verdict_kind_difference(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["result"] = dict(kind="invariant", name="x", slot=1, occurrence=0, traceStates=2)
        row = pair(REPORT, 0, ref, 1.0, 2, 3)
        self.assertEqual(row["legacy_verdict"], "certified_violation")
        self.assertEqual(row["disagreement"], "result differs")

    def test_missing_or_failed_reference_is_never_agreement(self) -> None:
        self.assertIn("missing", pair(REPORT, 0, None, 1.0, 2, 3)["disagreement"])
        self.assertIn("failed", pair(REPORT, 0, dict(status="failed"), 1.0, 2, 3)["disagreement"])

    def test_packet_identity_difference(self) -> None:
        ref = copy.deepcopy(REF)
        ref["claim"]["input"] = "b" * 64
        self.assertEqual(pair(REPORT, 0, ref, 1.0, 2, 3)["disagreement"], "packet identity differs")


if __name__ == "__main__":
    unittest.main()

"""Regression for fractional verifier wall times in a real publish report."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from blind_evidence import verify_proof
from challenge.development import run
from driver import decode, digest, encode
from record_family_cases import PUBLISH


class ReportTiming(unittest.TestCase):
    host: Path

    def test_retained_report_keeps_timings_out_of_the_proof_packet(self):
        results = self.host / "results"
        retained = results / "publish"
        tools = decode((results / "installation.json").read_bytes())["tools"]
        # Require the original before calling the development reader. A missing
        # input must never fall back to launching another certification.
        original = (retained / "packet.json").read_bytes()
        with TemporaryDirectory() as scratch:
            out = Path(scratch) / "publish"
            row = run(self.host / "driver", tools, out, PUBLISH, "workers", "Worker", results)
            self.assertEqual((out / "packet.json").read_bytes(), original)
        self.assertEqual(row["evidence"]["receipt"], digest(original))
        phases = row["verification"]
        self.assertTrue(any(type(p["wall"]) is float and not p["wall"].is_integer() for p in phases))
        packet = decode(original)
        for field, value in (("wall", "1.5"), ("wall", float("inf")), ("wall", 0),
                             ("peak_bytes", 123.5)):
            with self.subTest(field=field, value=value):
                changed = [phases[0] | {field: value}, *phases[1:]]
                with self.assertRaisesRegex(ValueError, "wrong induction phases"):
                    verify_proof(row | {"verification": changed}, packet["request"])
        packet["artifact"]["subject"]["anchor"] = 2.5
        with self.assertRaisesRegex(ValueError, "non-integer data"):
            decode(encode(packet))


if __name__ == "__main__":
    ReportTiming.host = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()

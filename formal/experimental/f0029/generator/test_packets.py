"""Read-only replay staging tests on actual installed CLI packets."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from driver import decode
from generator.acceptance import stage
from generator.readings import read
from generator.variation import variation


class Staging(unittest.TestCase):
    pair: Path
    cohort: Path

    def test_stage_retained_packet(self) -> None:
        for root, name, model, carrier in [
            (self.pair, "safe", "example", "Peer"),
            (self.pair, "mutant", "example", None),
            (self.cohort, "publish", "workers", "Worker"),
            (self.cohort, "prepared", "three_rms", "RM"),
        ]:
            with self.subTest(name=name), TemporaryDirectory() as tmp:
                work = Path(tmp)
                row = read(root, name).row
                body = (root / name / "packet.json").read_bytes()
                (work / "packet.json").write_bytes(body)
                stage(work, row)
                check = work / "check"
                self.assertEqual((check / "selection").read_text(), model)
                self.assertEqual(decode((check / "surface.json").read_bytes()),
                                 decode(body)["request"]["surface"])
                if carrier:
                    self.assertEqual((check / "family").read_text(), carrier)
                    self.assertFalse((check / "candidate.json").exists())
                else:
                    self.assertEqual(decode((check / "candidate.json").read_bytes()), row["artifact"])
                    self.assertFalse((check / "family").exists())
                (work / "packet.json").write_bytes(body + b" ")
                with self.assertRaisesRegex(ValueError, "changed receipt"):
                    stage(work, row)

    def test_wrong_source_stops_before_installation(self) -> None:
        source = self.pair / "safe" / "source" / "safe.spock"
        with TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "wrong variation digest"):
            variation(Path(tmp), Path(tmp), source, "0" * 64, "example", "Peer")


if __name__ == "__main__":
    Staging.pair = Path(sys.argv.pop(1))
    Staging.cohort = Path(sys.argv.pop(1))
    unittest.main()

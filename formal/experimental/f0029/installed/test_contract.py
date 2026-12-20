"""Schema regressions only. The installed gate establishes actual receipts."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from blind_evidence import verify_proof
from driver import decode, distinct, induction_claim
from generator.readings import read
from installed.paired import cost, subject, timed


class FamilyReport(unittest.TestCase):
    saved: Path

    def setUp(self) -> None:
        self.request = decode((self.saved / "packet.json").read_bytes())["request"]
        self.row = json.loads((self.saved / "stdout").read_bytes(), object_pairs_hook=distinct)

    def test_required_endpoint_and_verifier_label_are_distinct(self) -> None:
        for production, endpoint, backing, other in [
            (True, "F0029.Bridge.Generated.everyPositive", "production", "structural"),
            (False, "F0029.Induction.Run.structuralEverySize", "structural", "production"),
        ]:
            with self.subTest(endpoint=endpoint):
                artifact = induction_claim(self.request, self.row["artifact"]["subject"],
                                           production=production)
                self.assertEqual(artifact["required_endpoint"], endpoint)
                self.assertNotIn("backing", artifact)
                self.row["artifact"] = artifact
                phase = self.row["verification"][-1]
                phase["backing"] = backing
                verify_proof(self.row, self.request, production=production)
                phase["backing"] = other
                with self.assertRaisesRegex(ValueError, "wrong family verification backing"):
                    verify_proof(self.row, self.request, production=production)
                phase["backing"] = backing
                artifact["required_endpoint"] = "F0029.Bridge.Generated.originalVerdict"
                with self.assertRaisesRegex(ValueError, "wrong induction claim"):
                    verify_proof(self.row, self.request, production=production)

    def test_disabled_deadlock_does_not_select_record_realization(self) -> None:
        request = dict(self.request, mandatory=[m for m in self.request["mandatory"] if m != "deadlock"])
        subject = dict(self.row["artifact"]["subject"], deadlock=False)
        artifact = induction_claim(request, subject, production=True)
        self.assertEqual(artifact["required_endpoint"], "F0029.Induction.Run.structuralEverySize")

    def test_archived_structural_receipt_cannot_satisfy_either_live_profile(self) -> None:
        self.assertEqual(read(self.saved.parent, "safe").row, self.row)
        self.assertEqual(read(self.saved.parent, "mutant").row["exit"], 1)
        for production in (False, True):
            with self.assertRaisesRegex(ValueError, "wrong induction phases"):
                verify_proof(self.row, self.request, production=production)

    def test_paired_subject_rejects_a_changed_deadlock_policy_or_predicate_order(self) -> None:
        surface = self.request["surface"]
        scope = self.row["artifact"]["subject"]
        subjects = []
        for profile in ("production", "structural"):
            self.row["artifact"] = induction_claim(self.request, scope, production=profile == "production")
            self.row["verification"][-1]["backing"] = profile
            subjects.append(subject(self.row, profile, "example", "Peer", surface))
        self.assertEqual(*subjects)
        for changed in (dict(deadlock=False), dict(invariants=scope["invariants"][::-1])):
            self.row["artifact"]["subject"] = scope | changed
            with self.assertRaisesRegex(ValueError, "wrong anchor, predicates or settings"):
                subject(self.row, "structural", "example", "Peer", surface)

    def test_paired_cost_preserves_fractional_timings_and_receipt(self) -> None:
        sample = cost(self.saved, self.row)
        self.assertGreater(sample["wall_ns"], sample["verify_ns"])
        self.assertGreater(sample["verify_ns"], 0)
        self.assertNotEqual(sample["verify_ns"] % 10**9, 0)
        self.assertEqual(sample["receipt"], self.row["evidence"]["receipt"])
        self.assertGreaterEqual(sample["peak_bytes"], self.row["peak_bytes"])

    def test_paired_cli_uses_one_canonical_input_and_four_output_directories(self) -> None:
        # Stop at the process boundary. The CLI includes the absolute path
        # in the IR and settings digest even for byte-identical sources.
        class AtLaunch(Exception):
            pass

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            source = root / "source" / "safe.spock"
            source.parent.mkdir()
            source.write_bytes((self.saved / "source/safe.spock").read_bytes())
            outputs = set()
            for profile in ("structural", "production"):
                for temperature in ("cold", "warm"):
                    work = root / f"{profile}-{temperature}"
                    with patch("subprocess.Popen", side_effect=AtLaunch) as launch:
                        with self.assertRaises(AtLaunch):
                            timed(root / profile, {}, work, source, "example", "Peer")
                    args = launch.call_args
                    self.assertEqual(Path(args.args[0][2]), source)
                    self.assertEqual(args.kwargs["cwd"], source.parent)
                    outputs.add(Path(args.kwargs["stdout"].name).parent)
            self.assertEqual(len(outputs), 4)


if __name__ == "__main__":
    FamilyReport.saved = Path(sys.argv.pop(1))
    unittest.main()

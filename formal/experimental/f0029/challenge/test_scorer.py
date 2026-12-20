"""Exercise the challenge scorer against retained installed development results."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from blind_evidence import Snapshot
from challenge import trial
from challenge.freeze import DRIVER, HERE, sha
from driver import decode, digest, encode


class Scorer(unittest.TestCase):
    drivers: Path
    paired: Path

    def test_production_freeze_and_score_entry_points(self):
        # Exercise the real gates on the accepted installation. Only the outer
        # challenge envelope is new. Preserve the original commands and receipts.
        def recipe(*args, rejection=None):
            run = subprocess.run(["just", "--justfile", HERE / "justfile", *args],
                                 text=True, capture_output=True)
            if rejection is None:
                self.assertEqual(run.returncode, 0, run.stderr)
            else:
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(rejection, run.stderr)
            return run.stdout.strip()

        with TemporaryDirectory(dir="/private/tmp") as directory:
            base = Path(directory)
            manifest = base / "development.json"
            fingerprint = recipe("freeze", self.drivers / "production", DRIVER, manifest)
            self.assertEqual(fingerprint, sha(manifest))
            pins = decode(manifest.read_bytes())
            lock = decode((self.paired / "installations.json").read_bytes())["production"]
            self.assertEqual(pins["lock"]["tools"], lock["tools"])
            self.assertEqual(len(pins["inventory"]["sources"]), 365)
            recipe("verify", manifest, fingerprint)
            root = base / "challenge576-first"
            root.mkdir()
            moved = root / manifest.name
            moved.write_bytes(manifest.read_bytes())
            recipe("verify", moved, fingerprint, rejection="changed trial directory")

            safe = self.paired / "barrier/safe.spock"
            mutant = self.paired / "mutant/source/mutant.spock"
            cases = trial.inputs("example", "Peer", str(safe), sha(safe), str(mutant), sha(mutant))
            runs = []
            retained = [self.paired / "barrier-production-warm", self.paired / "mutant"]
            for case, original in zip(cases, retained, strict=True):
                work = root / case["id"]
                work.mkdir()
                source = Path(case["directory"]) / case["entry"]
                trial.save(work / source.name, source.read_bytes())
                for filename in ("record.json", "stdout", "stderr"):
                    trial.save(work / filename, (original / filename).read_bytes())
                runs.append(decode((work / "record.json").read_bytes()))
            seal = trial.save(root / "capture.json", encode(dict(manifest=fingerprint, cases=cases, runs=runs)))
            out = base / "score"
            recipe("score", manifest, fingerprint, "0" * 64, out, rejection="changed capture")
            recipe("score", manifest, fingerprint, seal, out)
            for case, original in zip(cases, retained, strict=True):
                self.assertEqual((out / (case["id"] + ".packet.json")).read_bytes(),
                                 (original / "packet.json").read_bytes())
            result = decode((out / "safe.json").read_bytes())
            self.assertEqual(result["dimensions"]["production_correspondence"], "established")
            self.assertEqual(decode((out / "mutant.json").read_bytes())["status"], "violation")

    def test_single_model_exports_are_stable_but_receipts_are_fresh(self):
        # #597. Use only public development inputs, in fresh exporter processes
        # with exactly the flags used by proof/bundle.rs. Do not recertify.
        exporter = self.drivers / "production/proof-only/surface_ast_dump"
        tools = decode((self.drivers / "tools.json").read_bytes())
        self.assertEqual(digest(exporter.read_bytes()), tools["production"]["exporter"])
        for family in ("barrier", "lockage"):
            with self.subTest(family=family):
                cold, warm = [self.paired / f"{family}-production-{t}" for t in ("cold", "warm")]
                a, b = [decode((d / "packet.json").read_bytes())["request"] for d in (cold, warm)]
                self.assertEqual(a["surface"], b["surface"])
                for key in ("graph", "settings"):
                    self.assertEqual(a["identity"][key], b["identity"][key])
                self.assertNotEqual(a["identity"]["invocation"], b["identity"]["invocation"])
                self.assertNotEqual(digest((cold / "packet.json").read_bytes()),
                                    digest((warm / "packet.json").read_bytes()))
                surface = a["surface"]
                model, = surface["models"]
                self.assertEqual(surface["lowered"], {model: None})
                outputs = set()
                for _ in range(8):
                    run = subprocess.run([exporter, surface["entry"]], cwd=self.paired / family,
                                         env=dict(os.environ, VRAI_CAPTURE="1"),
                                         check=True, capture_output=True)
                    outputs.add(run.stdout)
                    self.assertEqual(decode(run.stdout), surface)
                    edges = [line for line in run.stderr.splitlines() if line.startswith(b"#273 edges ")]
                    self.assertEqual(set(edges), {b"#273 edges []"})
                self.assertEqual(len(outputs), 1)

    def retained(self, name: str) -> tuple[dict, dict]:
        directory = self.drivers / "rejection" if name == "rejection" else self.paired / name
        record = decode((directory / "record.json").read_bytes())
        binary, _, source, _, model, _, *suffix = record["command"]
        installation = Path(binary).parent
        self.assertEqual(installation.parent, self.drivers)
        path = Path(source)
        body = path.read_bytes()
        case = dict(entry=path.name, model=model, files={path.name: digest(body)})
        if suffix:
            case["carrier"] = suffix[1]
        self.assertEqual(record["command"], trial.command(installation, path.parent, case))
        stdout = (directory / "stdout").read_bytes()
        self.assertEqual(digest(stdout), record["stdout"])
        tools = decode((self.drivers / "tools.json").read_bytes()).get(installation.name, {})
        snapshot = Snapshot(record, {path.name: body}, stdout)
        row, observed, packet = trial.assess(installation, tools, case, snapshot)
        if packet is not None:
            self.assertEqual(packet, (directory / "packet.json").read_bytes())
        return row, observed

    def test_production_covers_both_endpoints_and_the_four_dimensions(self):
        for name in ("lockage-production-warm", "barrier-production-warm"):
            with self.subTest(name=name):
                family, result = self.retained(name)
                self.assertEqual(result["dimensions"], dict(
                    invariant_preservation="established", fault_freedom="established",
                    deadlock_freedom="established", production_correspondence="established"))
                self.assertEqual(result["verifier_endpoints"], [
                    "F0029.Bridge.Generated.everyPositive", "F0029.Bridge.Generated.originalVerdict"])

    def test_user_violation_only_refutes_invariant_preservation(self):
        family, _ = self.retained("barrier-production-warm")
        mutant, result = self.retained("mutant")
        trial.require_pair(family, mutant)
        self.assertEqual(result["dimensions"], dict(
            invariant_preservation="refuted", fault_freedom="unassessed",
            deadlock_freedom="unassessed", production_correspondence="unassessed"))
        self.assertEqual((result["violated"], result["occurrence"], result["slot"],
                          result["trace_states"]), ("State::property", 0, 0, 6))

    def test_open_progress_credits_no_parts_and_deadlock_only_refutes_progress(self):
        family, result = self.retained("blocked")
        self.assertEqual(result["dimensions"], dict(
            invariant_preservation="open", fault_freedom="open",
            deadlock_freedom="open", production_correspondence="unassessed"))
        with self.assertRaisesRegex(ValueError, "no automatic family proof"):
            trial.require_pair(family, self.retained("mutant")[0])
        deadlock, result = self.retained("deadlock")
        self.assertEqual(result["dimensions"], dict(
            invariant_preservation="unassessed", fault_freedom="unassessed",
            deadlock_freedom="refuted", production_correspondence="unassessed"))
        with self.assertRaisesRegex(ValueError, "user invariant violation"):
            trial.require_pair(self.retained("barrier-production-warm")[0], deadlock)

    def test_rejected_realization_is_neither_a_proof_nor_a_refutation(self):
        _, result = self.retained("rejection")
        self.assertEqual(result["status"], "evidence_failure")
        self.assertEqual(result["dimensions"], dict(
            invariant_preservation="unassessed", fault_freedom="unassessed",
            deadlock_freedom="unassessed", production_correspondence="unassessed"))
        self.assertNotIn("backing", result)
        self.assertNotIn("verifier_endpoints", result)

    def test_failure_categories_do_not_cross_credit_other_dimensions(self):
        # Classification only. These edits to a diagnosis are not replay evidence.
        row, _ = self.retained("deadlock")
        for failure in ("stepFault", {"predicateFault": {"slot": 0}}, "generated"):
            row["evidence"]["conclusion"]["failure"] = failure
            self.assertEqual(trial.dimensions(row), dict(
                invariant_preservation="unassessed",
                fault_freedom="unassessed" if failure == "generated" else "refuted",
                deadlock_freedom="unassessed", production_correspondence="unassessed"))

    def test_deadlock_off_or_repeating_one_predicate_is_insufficient(self):
        mutant, _ = self.retained("mutant")
        family, _ = self.retained("barrier-production-warm")
        subject = family["artifact"]["subject"]
        for change in (dict(deadlock=False), dict(invariants=subject["invariants"][:1] * 2)):
            family["artifact"]["subject"] = subject | change
            with self.assertRaisesRegex(ValueError, "deadlock checking"):
                trial.require_pair(family, mutant)

    def test_structural_family_and_real_violation_do_not_pass(self):
        family, result = self.retained("barrier-structural-warm")
        self.assertEqual(result["dimensions"]["production_correspondence"], "unassessed")
        mutant, _ = self.retained("mutant")
        with self.assertRaisesRegex(ValueError, "production"):
            trial.require_pair(family, mutant)

    def test_endpoint_or_label_alone_cannot_pass(self):
        mutant, _ = self.retained("mutant")
        for field, value in (("required_endpoint", "F0029.Bridge.Generated.originalVerdict"),
                             ("backing", "structural")):
            family, _ = self.retained("barrier-production-warm")
            part = family["artifact"] if field == "required_endpoint" else family["verification"][-1]
            part[field] = value
            with self.assertRaisesRegex(ValueError, "production"):
                trial.require_pair(family, mutant)


if __name__ == "__main__":
    Scorer.drivers, Scorer.paired = (Path(p).resolve(strict=True) for p in sys.argv[1:])
    unittest.main(argv=sys.argv[:1])

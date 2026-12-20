"""Exercise #579 input custody with the real Surface exporter, without Lean."""

from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase

from action_trial import inspect, prepare
from driver import decode, digest


FIXTURE = Path(__file__).parent / "fixtures/withdraw.action"


class ActionTrial(TestCase):
    def setUp(self) -> None:
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.dump = Path(os.environ["ACTION_DUMP"]).resolve(strict=True)
        self.declaration = FIXTURE.read_bytes()
        self.commitment = digest(self.declaration)

    def export(self, body: bytes, name: str = "trial") -> Path:
        path = self.root / (name + ".action")
        path.write_bytes(body)
        out = self.root / name
        prepare(path, digest(body), out)
        subprocess.run(["just", "experimental-action-input", self.dump,
                        out / "trial.spock", "workers", out / "proof"], check=True)
        return out

    def test_exact_bytes_and_no_overwrite(self) -> None:
        body = self.declaration.replace(b"\n", b"\r\n")
        out = self.export(body)
        with redirect_stdout(StringIO()):
            inspect(self.dump, digest(body), out)
        info = decode((out / "input.json").read_bytes())
        self.assertEqual(info["declaration_sha256"], digest(body))
        self.assertIn(body, (out / "trial.spock").read_bytes())
        self.assertEqual(info["export_sha256"], digest((out / "proof/surface.json").read_bytes()))
        self.assertEqual(info["proof_sha256"], {
            path.name: digest(path.read_bytes()) for path in (out / "proof").glob("*.lean")
        })
        with self.assertRaises(FileExistsError):
            prepare(FIXTURE, self.commitment, out)

    def test_changed_declaration_stops_before_materialization(self) -> None:
        out = self.root / "trial"
        with self.assertRaisesRegex(ValueError, "action digest mismatch"):
            prepare(FIXTURE, digest(self.declaration.rstrip()), out)
        self.assertFalse(out.exists())

    def test_rejected_first_attempt_survives_a_second_invocation(self) -> None:
        out = self.root / "capture"
        # Neither rejection may reach compilation.
        # Bound the failure log even if a redirection regression makes it grow.
        command = [
            "bash", "-c", 'ulimit -f 1024; exec "$@"', "trial-test",
            "just", "experimental-action-trial", "unused", "unused", self.dump, FIXTURE,
        ]
        result = subprocess.run([*command, "0" * 64, out], capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        log = (out / "run.log").read_bytes()
        self.assertIn(b"action digest mismatch", log)
        self.assertIn(b"action digest mismatch", result.stdout)
        status = (out / "exit").read_bytes()
        self.assertNotEqual(int(status), 0)
        retry = subprocess.run([*command, self.commitment, out], capture_output=True)
        self.assertNotEqual(retry.returncode, 0)
        self.assertEqual((out / "run.log").read_bytes(), log)
        self.assertEqual((out / "exit").read_bytes(), status)
        self.assertFalse((out / "input").exists())

    def test_other_guard_with_identical_spans_is_rejected(self) -> None:
        out = self.export(self.declaration)
        other = self.export(self.declaration.replace(b"==", b"!="), "other")
        (out / "proof/surface.json").write_bytes((other / "proof/surface.json").read_bytes())
        with self.assertRaisesRegex(ValueError, "export differs"):
            inspect(self.dump, self.commitment, out)
        self.assertFalse((out / "input.json").exists())

    def test_substituted_proof_input_is_rejected(self) -> None:
        for name in ("InductionSelect.lean", "ParametricInput.lean", "FamilyActionEvidence.lean"):
            with self.subTest(name=name):
                out = self.export(self.declaration, name)
                (out / "proof" / name).write_bytes(b"-- substituted proof input\n")
                with self.assertRaisesRegex(ValueError, "proof input"):
                    inspect(self.dump, self.commitment, out)

    def test_changed_parameter_type_is_rejected(self) -> None:
        body = self.declaration.replace(b"w: Worker", b"w: Phase")
        with self.assertRaisesRegex(ValueError, "action interface"):
            inspect(self.dump, digest(body), self.export(body))

    def test_extra_method_is_rejected(self) -> None:
        body = self.declaration + b"\n    fn extra(self) -> Bool { true }\n"
        with self.assertRaisesRegex(ValueError, "one advance"):
            inspect(self.dump, digest(body), self.export(body))

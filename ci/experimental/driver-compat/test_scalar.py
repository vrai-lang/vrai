"""Filesystem checks only. Stand in for the two unavailable guarded processes."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import live
import scalar


class Custody(unittest.TestCase):
    def setUp(self) -> None:
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.path = Path(root.name)
        self.profile = scalar.Profile(self.path, live.Installation(self.path, "", False), self.path)
        self.packet = b'{"observed":{"run":"nonce"},"requested":{"run":"nonce"},"origin":null}'
        self.pin = b'{"run":"nonce"}'
        (self.path / "packet.json").write_bytes(self.packet)
        (self.path / "expected.json").write_bytes(self.pin)
        self.phases: list[str] = []

    def exchange(self, challenge: str, fault: str = "") -> None:
        calls = scalar.TRIALS[:scalar.TRIALS.index(challenge)]
        (self.path / "ready").write_text(json.dumps(
            dict(challenge=challenge, provider=scalar.CONTRACT, fault=False)))

        def phase(_profile: scalar.Profile, cwd: Path, name: str, source: bytes,
                  _seal: bytes) -> subprocess.CompletedProcess[bytes]:
            self.phases.append(name)
            packet = (cwd / "packet.json").read_bytes()
            self.assertEqual((cwd / "input").read_text(), live.digest(packet))
            self.assertEqual((cwd / "expected.json").read_bytes(), self.pin)
            if challenge == "identity":
                body = json.loads(packet)
                self.assertEqual(body["requested"], body["observed"])
                self.assertNotEqual(body["requested"], json.loads(self.pin))
                return subprocess.CompletedProcess([], 1, b"strict observation")
            if challenge == "stale":
                self.assertIn(b'IO.FS.writeFile "packet.json"', source)
                (cwd / "packet.json").write_bytes(packet + b" ")
                return subprocess.CompletedProcess([], 1, b"kernel_rfl failed")
            if name == "B1Provider":
                if fault == "proof":
                    return subprocess.CompletedProcess([], 1, b"proof failed")
                (cwd / "B1Provider.olean").write_bytes(b"fresh")
                return subprocess.CompletedProcess([], 0, b"")
            self.assertEqual(name, "B1Emit")
            if fault == "object":
                (cwd / "B1Provider.olean").write_bytes(b"other")
            if fault == "receipt":
                (cwd / "claim.json").write_bytes(b"forbidden")
            (cwd / "checked.packet").write_bytes(packet + (b" " if fault == "echo" else b""))
            (cwd / "proposal.json").write_bytes(b"test proposal")
            if challenge == "proof":
                self.assertIn(b"= 1 := by rfl", source)
                return subprocess.CompletedProcess([], 1, b"provider checked 1\nrfl failed")
            return subprocess.CompletedProcess([], 0, b"provider checked 1")

        with patch.object(scalar.Profile, "phase", phase), patch.object(
                scalar.Profile, "seal", return_value=b"seal"):
            scalar.serve(self.path, self.profile, b"seal", calls)
        self.assertEqual(self.phases.count("B1Provider"), 1)
        self.assertEqual(calls[-1], challenge)

    def test_failed_quotation_never_emits(self) -> None:
        for challenge in ("identity", "stale"):
            with self.subTest(challenge=challenge):
                self.phases.clear()
                self.exchange(challenge)
                self.assertEqual(self.phases, ["B1Provider"])
                self.assertFalse((self.path / "proposal.json").exists())
                self.assertEqual((self.path / "response").read_bytes(), b"")

    def test_failed_process_discards_proposal(self) -> None:
        self.exchange("proof")
        self.assertEqual(self.phases, ["B1Provider", "B1Emit"])
        self.assertEqual(json.loads((self.path / "done").read_bytes())["exit"], 1)
        self.assertFalse((self.path / "proposal.json").exists())
        self.assertEqual((self.path / "response").read_bytes(), b"")

    def test_provider_failure_has_no_retry(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "proof rejected"):
            self.exchange("clean", "proof")
        self.assertEqual(self.phases, ["B1Provider"])
        self.assertFalse((self.path / "done").exists())

    def test_changed_object_or_echo_rejected(self) -> None:
        for fault in ("object", "echo"):
            with self.subTest(fault=fault), self.assertRaisesRegex(RuntimeError, "object or quoted"):
                self.exchange("clean", fault)
        self.assertFalse((self.path / "done").exists())

    def test_no_issuance(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "unexpected issuance"):
            self.exchange("clean", "receipt")
        self.assertFalse((self.path / "done").exists())

    def test_success_binds_response(self) -> None:
        self.exchange("clean")
        self.assertEqual(self.phases, ["B1Provider", "B1Emit"])
        status = json.loads((self.path / "done").read_bytes())
        self.assertEqual(status["exit"], 0)
        self.assertEqual(status["digest"], live.digest(b"test proposal"))
        self.assertEqual((self.path / "checked.packet").read_bytes(), self.packet)

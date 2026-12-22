"""Test the filesystem exchange with a double only at the unavailable guard."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import live


class Export(unittest.TestCase):
    def test_guard_workspace_is_private_even_with_a_different_system_temp(self) -> None:
        with TemporaryDirectory() as other, patch("tempfile.tempdir", other):
            with live.private_export() as scratch:
                root = Path(scratch).resolve()
                self.assertEqual(root.parent, Path("/tmp").resolve())
                self.assertEqual(root.stat().st_mode & 0o077, 0)
            self.assertFalse(root.exists())


class Exchange(unittest.TestCase):
    def setUp(self) -> None:
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        self.packet = b'{"case":"exchange"}'
        (self.path / "packet.json").write_bytes(self.packet)
        self.calls: list[str] = []
        self.base = live.Library(self.path, live.Installation(self.path, "base", False),
                                 self.path / "base", self.path)
        self.frozen = live.Library(self.path, live.Installation(self.path, "source", True),
                                   self.path / "source", self.path)
        self.base.scratch.mkdir()
        self.frozen.scratch.mkdir()
        self.selector = self.frozen.scratch / "Preflight.olean"
        self.selector.write_bytes(b"selector object")
        self.manifest = live.probe_manifest(self.frozen, self.base)

    def send(self, provider: str | None, fault: bool = False, *, code: int = 0,
             diagnostic: bytes = b"", reply: bytes | None = b"proposal",
             tamper: str | None = None) -> None:
        def process(lib: live.Library, cwd: Path, name: str) -> subprocess.CompletedProcess[bytes]:
            self.assertIs(lib, self.base if provider == live.HALT else self.frozen)
            self.assertEqual(name, {live.SOURCE: "Source", live.RECORD: "Recording",
                                    live.HALT: "Halt", None: "SelectInput"}[provider])
            self.assertEqual((cwd / "input").read_text(), live.digest(self.packet))
            if reply is not None:
                (cwd / "proposal.json").write_bytes(reply)
            if tamper:
                (cwd / tamper).write_bytes(b"substitution")
            return subprocess.CompletedProcess([name], code, diagnostic)

        (self.path / "ready").write_text(json.dumps(dict(provider=provider, fault=fault)))
        with patch.object(live.Library, "invoke", autospec=True, side_effect=process) as invoke:
            try:
                live.request(self.path, self.frozen, self.base, self.calls, self.manifest)
            finally:
                self.assertEqual(invoke.call_count, 1)

    def test_stale_selector_stops_before_process(self) -> None:
        self.selector.write_bytes(b"another object")
        with self.assertRaisesRegex(RuntimeError, "stale probe manifest"):
            live.request(self.path, self.frozen, self.base, self.calls, self.manifest)
        self.assertFalse((self.path / "done").exists())
        self.assertEqual(self.calls, [])

    def test_selector_changed_during_check_withholds(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "probe changed"):
            self.send(None, tamper="source/Preflight.olean")
        self.assertFalse((self.path / "done").exists())
        self.assertEqual(self.calls, [])

    def test_changed_leaf_refuses_without_retry(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "probe changed"):
            self.send(live.SOURCE, tamper="Source.lean")
        self.assertEqual(self.calls, [live.SOURCE])
        self.assertFalse((self.path / "done").exists())

    def test_single_process_and_bound_bytes(self) -> None:
        for provider in [None, live.SOURCE, live.RECORD, live.HALT]:
            self.send(provider)
            status = json.loads((self.path / "done").read_bytes())
            self.assertEqual(status["provider"], provider)
            self.assertEqual(status["digest"], live.digest(b"proposal"))
        self.assertEqual(self.calls, [live.SOURCE, live.RECORD, live.HALT])

    def test_budget_is_preflight_only(self) -> None:
        self.send(None, code=1, diagnostic=b"B0 budget exhausted: .packet 128 127", reply=None)
        self.assertTrue(json.loads((self.path / "done").read_bytes())["budget"])
        self.assertEqual(self.calls, [])

    def test_proof_fault_cannot_hide_failed_import(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "intended failing proof"):
            self.send(live.SOURCE, True, code=1, diagnostic=b"missing module", reply=None)
        self.assertFalse((self.path / "done").exists())

    def test_proof_error_preserves_failure_even_with_proposal(self) -> None:
        self.send(live.SOURCE, True, code=1,
                  diagnostic=b"rfl failed: Pillar.Issuer.source = Pillar.Issuer.recording")
        self.assertEqual(json.loads((self.path / "done").read_bytes())["exit"], 1)
        self.assertEqual(self.calls, [live.SOURCE])

    def test_changed_bytes_or_claim_stop_publication(self) -> None:
        for file in ["packet.json", "claim.json"]:
            (self.path / "packet.json").write_bytes(self.packet)
            with self.assertRaises(RuntimeError):
                self.send(live.RECORD, tamper=file)
            self.assertFalse((self.path / "done").exists())

    def test_nonzero_exit_has_no_retry(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "Halt failed"):
            self.send(live.HALT, code=-9)
        self.assertEqual(self.calls, [live.HALT])
        self.assertFalse((self.path / "done").exists())

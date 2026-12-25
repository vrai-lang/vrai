"""The shares of the hosted baseline, the cap on Lean, and what its summary fails. `just hosted-test`."""
import contextlib
import fcntl
import io
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import hosted

SAFE = ("spock/examples/escrow_ghost.spock", "conserved_escrow")


class Plan(unittest.TestCase):
    def test_every_identity_is_in_exactly_one_share(self) -> None:
        keys = hosted.chosen("baseline")
        self.assertEqual(len(keys), 294)
        self.assertCountEqual([k for share in hosted.shares(keys, hosted.SHARDS) for k in share], keys)

    def test_a_trial_takes_the_named_models_only(self) -> None:
        self.assertEqual(hosted.chosen("baseline escrow_ghost::conserved_escrow"), [SAFE])

    def test_what_is_not_listed_is_refused(self) -> None:
        for run in ("", "all", "baseline no::such"):
            with self.assertRaises(SystemExit):
                hosted.chosen(run)


class Cap(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        real = Path(tmp.name) / "real"
        real.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        real.chmod(0o755)
        self.cap = Path(tmp.name) / "cap"
        hosted.cap(self.cap, "/bin/echo", real)

    def lean(self, *args: str, timeout: float = 30) -> list[str]:
        return subprocess.check_output([self.cap / "lean", *args], text=True, timeout=timeout).splitlines()

    def test_every_limit_above_the_cap_is_lowered(self) -> None:
        self.assertEqual(self.lean("-j1", "-M8192", "-M4096", "-o", "a b"),
                         ["-j1", f"-M{hosted.LIMIT_MB}", "-M4096", "-o", "a b"])
        found = subprocess.check_output([self.cap / "elan", "which", "lean"], text=True)
        self.assertEqual(found.strip(), str(self.cap / "lean"))

    def test_a_process_at_the_cap_waits_for_the_one_that_runs(self) -> None:
        with (self.cap / "slot.lock").open("w") as running:
            fcntl.flock(running, fcntl.LOCK_EX)
            self.assertEqual(self.lean("-M4096"), ["-M4096"])
            with self.assertRaises(subprocess.TimeoutExpired):
                self.lean("-M8192", timeout=1)
        self.assertEqual(self.lean("-M8192"), [f"-M{hosted.LIMIT_MB}"])


class Summary(unittest.TestCase):
    """One identity that coverage.tsv has as unverified by the CLI, with a result made up for it."""

    def setUp(self) -> None:
        want = hosted.ledger()
        self.key = next(k for k, r in want.items() if r["cli"] == "unverified")
        self.run = f"baseline {hosted.named(self.key)}"

    def held(self, result: dict | None, **more: object) -> tuple[int, str]:
        with tempfile.TemporaryDirectory() as tmp:
            found = Path(tmp) / "found"
            found.mkdir()
            if result is not None:
                one = dict(entry=self.key[0], model=self.key[1], ms=5, cpu_s=1.0, peak_mb=100,
                           ordinary="not asked", result=result)
                (found / "row-0-0.json").write_text(json.dumps(one | more))
            with contextlib.redirect_stdout(io.StringIO()):
                code = hosted.summary(self.run, found, Path(tmp) / "out")
            return code, (Path(tmp) / "out/summary.md").read_text()

    def test_a_result_as_in_the_ledger_passes(self) -> None:
        code, text = self.held(dict(status="unverified", reason="resource limit"))
        self.assertEqual(code, 0, text)

    def test_a_missing_row_fails(self) -> None:
        code, text = self.held(None)
        self.assertEqual(code, 1)
        self.assertIn("no result", text)

    def test_a_differing_status_fails(self) -> None:
        code, text = self.held(dict(status="assumptions-checked", semantics="v1.1", assumptions=[1], omitted=[]))
        self.assertEqual(code, 1)
        self.assertIn("status unverified → assumptions-checked", text)

    def test_a_process_over_the_cap_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="resource limit"), peak_mb=hosted.LIMIT_MB)
        self.assertEqual(code, 1)
        self.assertIn(f"used {hosted.LIMIT_MB} MB", text)

    def test_a_disagreement_of_the_ordinary_check_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="x"), ordinary="FAILED AssertionError")
        self.assertEqual(code, 1)


if __name__ == "__main__":
    unittest.main()

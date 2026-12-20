#!/usr/bin/env python3
"""The Linux guard's contract. The pure checks run anywhere; the live ones need Linux and a
stock elan Lean, and are skipped elsewhere."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import linux_lean  # noqa: E402

GIB = 1 << 30


def stock_lean() -> Path | None:
    toolchains = Path.home() / ".elan/toolchains"
    found = sorted(toolchains.glob("leanprover--lean4---v4.*/bin/lean")) if toolchains.is_dir() else []
    return found[-1] if found else None


class Limits(unittest.TestCase):
    def test_limits_match_the_mac_guard(self):
        self.assertEqual(linux_lean.CAP, 16 * GIB)
        self.assertEqual((linux_lean.CPU_SECONDS, linux_lean.WALL_SECONDS), (900, 1080))
        self.assertEqual(linux_lean.FILE_LIMIT, 64 << 20)
        self.assertEqual(linux_lean.SWAP_GROWTH, 256 << 20)

    def test_only_single_threaded_stock_lean(self):
        with self.assertRaises(ValueError):
            linux_lean.parse(["/usr/bin/lean", "-j1", "X.lean"])
        with self.assertRaises(ValueError):
            linux_lean.parse(["X.lean"])
        lean = stock_lean()
        if lean is None:
            self.skipTest("no stock elan Lean")
        with self.assertRaises(ValueError):
            linux_lean.parse([str(lean), "X.lean"])
        with self.assertRaises(ValueError):
            linux_lean.parse([str(lean), "-j1", "--run", "X.lean"])
        self.assertEqual(linux_lean.parse(["--lean-path", "/m", str(lean), "-j1", "X.lean"])[1:], ["-j1", "X.lean"])

    def test_memory_checks(self):
        pool = 16 * GIB
        linux_lean.check((0.0, 0, 0, 0), 0, pool, True)
        for state, admission in [((0.0, 0, 1, 0), True),            # no room for a full slot
                                 ((0.0, 0, 0, 16 * GIB), False),     # own tree at the cap
                                 ((0.0, 256 << 20, 0, 0), False),    # swap growth
                                 ((11.0, 0, 0, 0), False),           # sustained full stall
                                 ((0.0, 0, 16 * GIB, 1), False)]:    # every Lean at the pool
            with self.assertRaises(RuntimeError):
                linux_lean.check(state, 0, pool, admission)


@unittest.skipUnless(sys.platform.startswith("linux") and stock_lean(), "needs Linux and a stock elan Lean")
class Live(unittest.TestCase):
    def guard(self, source: str) -> tuple[int, dict, str]:
        with tempfile.TemporaryDirectory() as d:
            Path(d, "T.lean").write_text(source)
            proc = subprocess.run([sys.executable, "-B", str(HERE / "linux_lean.py"), str(stock_lean()), "-j1",
                                   "-M16384", "T.lean"], cwd=d, capture_output=True, text=True)
        return proc.returncode, json.loads(proc.stderr.splitlines()[-1]), proc.stdout

    def test_status_line_is_the_mac_contract(self):
        code, status, out = self.guard("#eval 1 + 1\n")
        self.assertEqual(code, 0, out)
        self.assertEqual((status["exit"], status["mode"], status["stop_reason"], status["guard"]),
                         (0, "direct", None, "linux"))
        self.assertTrue(0 < status["peak_bytes"] < 16 * GIB)
        self.assertIn("2", out)

    def test_lean_failure_is_reported_not_hidden(self):
        code, status, _ = self.guard("theorem t : False := by decide\n")
        self.assertNotEqual(code, 0)
        self.assertEqual(status["exit"], code)

    def test_confined_child_has_no_network(self):
        # The same preexec confinement Lean runs under: a fresh network namespace has no
        # route, so a connection attempt fails before any packet leaves.
        probe = "import socket\ntry:\n    socket.create_connection(('1.1.1.1', 53), timeout=3)\n    print('connected')\n" \
                "except OSError as e:\n    print('refused', e.errno)\n"
        proc = subprocess.run([sys.executable, "-c", probe], preexec_fn=linux_lean.confine,
                              capture_output=True, text=True)
        self.assertTrue(proc.stdout.startswith("refused"), proc.stdout + proc.stderr)

if __name__ == "__main__":
    unittest.main()

"""Private /3 process boundary. No production guard, admission lock or compiler."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PHASE = runpy.run_path(str(HERE / "phase.py"))
BOOTSTRAP = (HERE / "guard_source.py").read_text()
LANE = "/shared/lane_lean.py"
PINS = [sha256(marker).hexdigest() for marker in (b"entry", b"admission")]
LEAN = "/toolchain/bin/lean"
LIB = "/checker/b1/lib"


class GuardLaunch(unittest.TestCase):
    def setUp(self) -> None:
        self.enterContext(chdir(self.enterContext(TemporaryDirectory())))
        Path("packet.json").write_bytes(b"retained packet")

    def invoke(self, name: str, status: int) -> None:
        before = json.dumps(PHASE["inventory"]())
        argv = ["-c", BOOTSTRAP, LANE, *PINS, LEAN, LIB, name, before]
        search = LIB + (":" + str(Path.cwd()) if name == "B1Emit" else "")
        expected = [sys.executable, "-IBS", "-c", BOOTSTRAP, LANE, *PINS,
                    "--lean-path", search, LEAN, "-j1", "-M16384", "-s65536",
                    "-DwarningAsError=true"]
        if name == "B1Provider":
            expected += ["-o", "B1Provider.olean"]
        expected.append(name + ".lean")

        def guarded(cmd: list[str], *, capture_output: bool) -> subprocess.CompletedProcess[bytes]:
            self.assertTrue(capture_output)
            self.assertEqual(cmd, expected)
            if name == "B1Provider":
                Path("B1Provider.olean").write_bytes(b"proof marker")
            else:
                Path("proposal.json").write_bytes(b"reply marker")
            if name == "B1Emit":
                Path("checked.packet").write_bytes(Path("packet.json").read_bytes())
            result = dict(exit=status, mode="direct", stop_reason=None, wall=1, peak_bytes=10)
            return subprocess.CompletedProcess(cmd, status, b"provider checked 1 constants and 2 imports",
                                               json.dumps(result).encode())

        out, err = StringIO(), StringIO()
        with patch.object(sys, "argv", argv), patch.object(subprocess, "run", side_effect=guarded) as run, \
                redirect_stdout(out), redirect_stderr(err):
            if status:
                with self.assertRaises(SystemExit) as failure:
                    PHASE["main"]()
                self.assertEqual(failure.exception.code, status)
                self.assertEqual((out.getvalue(), err.getvalue()), ("", ""))
            else:
                PHASE["main"]()
                self.assertEqual(out.getvalue(), "certified\n" if name == "B1Emit" else "")
                self.assertEqual(json.loads(err.getvalue())["files"], PHASE["inventory"]())
        run.assert_called_once()

    def test_real_adapter_uses_verified_buffers_without_import_or_cache_selection(self) -> None:
        # Inert temporary markers can only refuse. The distinctive exit proves
        # the source pair ran in place without lookup or a cached module.
        pool = Path(self.enterContext(TemporaryDirectory())).resolve()
        lane = pool / "lane_lean.py"
        guard = pool / "lean_guard.py"
        guard.write_text("marker = 'source'\n")
        lane.write_text("""
import sys
from pathlib import Path
def no_cache(event, args):
    if event == "open" and str(args[0]).endswith(".pyc"):
        raise RuntimeError("unexpected cache selection")
sys.addaudithook(no_cache)
sys.meta_path.clear()
import lean_guard
if (__file__ == sys.argv[0] and lean_guard.marker == "source" and
        Path(lean_guard.__file__) == Path(__file__).with_name("lean_guard.py")):
    sys.exit(37)
sys.exit(38)
""")
        pins = [sha256(path.read_bytes()).hexdigest() for path in (lane, guard)]
        args = [sys.executable, "-IBS", "-c", (HERE / "phase.py").read_text(),
                BOOTSTRAP, str(lane), *pins, LEAN, LIB, "B1Select", json.dumps(PHASE["inventory"]())]
        for expected in (37, 1):
            result = subprocess.run(args, capture_output=True, timeout=10)
            self.assertEqual(result.returncode, expected)
            self.assertEqual((result.stdout, result.stderr), (b"", b""))
            self.assertFalse(Path("proposal.json").exists())
            guard.write_text("marker = 'changed'\n")

    def test_selector_gets_only_the_pinned_library(self) -> None:
        self.invoke("B1Select", 0)

    def test_proof_and_emission_use_the_same_bootstrap_and_pair(self) -> None:
        self.invoke("B1Provider", 0)
        self.invoke("B1Emit", 0)

    def test_failed_emission_never_retries_or_reports_even_with_output_files(self) -> None:
        self.invoke("B1Provider", 0)
        self.invoke("B1Emit", 9)


if __name__ == "__main__":
    unittest.main()

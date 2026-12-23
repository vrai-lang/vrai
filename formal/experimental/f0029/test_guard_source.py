"""Inert, isolated source-selection controls. No compiler, slots or real guard."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_release as release


# Fail if a loader even attempts a cache read. No bytecode fixture is required.
CACHE = """
def audit(event, args):
    if event == "open" and str(args[0]).endswith(".pyc") and "lean_guard" in str(args[0]):
        sys.exit("cache lookup")
sys.addaudithook(audit)
"""
ALTERNATE = """
class RejectLookup:
    def find_spec(self, fullname, *args):
        if fullname == "lean_guard":
            sys.exit("alternate module lookup")
sys.meta_path.insert(0, RejectLookup())
"""
# Match the reviewed lane's import and pool calculation. Always stop before
# any real work and never produce a successful guard record.
LANE = """
import lean_guard
print(json.dumps([__file__, lean_guard.__file__, str(Path(lean_guard.__file__).resolve().parent),
                  lean_guard.marker, sys.argv]))
sys.exit("inert stop")
"""


class GuardSourceTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.pool = self.root / "pool"
        self.pool.mkdir()
        self.tools = release.Tools(self.pool, self.root / "lean",
                                   Path(sys.executable).resolve(), self.root / "rustc")
        self.guard = self.pool / "lean_guard.py"
        self.lane = self.tools.lane
        self.wrapper = self.root / "guarded-lean"
        self.modules = f"{self.root}:{self.root / 'modules'}"

    def stage(self, sentinel: str = "") -> None:
        self.guard.write_text("marker = 'checked source'\nprint('guard initialized')\n")
        self.lane.write_text("from pathlib import Path\nimport json, sys\n"
                             "sys.path.insert(0, str(Path(__file__).resolve().parent))\n"
                             + sentinel + LANE)
        pins = {p.name: sha256(p.read_bytes()).hexdigest() for p in (self.lane, self.guard)}
        with patch.dict(release.PINS["tools"], pins):
            self.wrapper.write_bytes(release.launcher(self.tools))

    def launch(self) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, "-IBS", self.wrapper, "probe"], cwd=self.root,
                              env={"LEAN_PATH": self.modules}, text=True, capture_output=True)

    def check_marker(self, result: subprocess.CompletedProcess[str]) -> None:
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stderr.strip(), "inert stop")
        marker, record = result.stdout.splitlines()
        self.assertEqual(marker, "guard initialized")
        self.assertEqual(json.loads(record), [
            str(self.lane), str(self.guard), str(self.pool), "checked source",
            [str(self.lane), "--lean-path", self.modules, str(self.tools.lean), "probe"]])
        self.assertFalse((self.pool / "__pycache__").exists())

    def test_clean_canonical_sources_and_shared_pool(self) -> None:
        self.stage()
        self.check_marker(self.launch())

    def test_cache_lookup_excluded(self) -> None:
        self.stage(CACHE)
        self.check_marker(self.launch())

    def test_alternate_module_lookup_excluded(self) -> None:
        self.stage(ALTERNATE)
        self.check_marker(self.launch())

    def test_bootstrap_itself_excludes_cache_and_module_lookup(self) -> None:
        self.stage()
        # Install the sentinels before either source loads, including the time
        # before the lane's own import statement. No alternate file is created.
        pins = {p.name: release.digest(p) for p in (self.lane, self.guard)}
        with patch.dict(release.PINS["tools"], pins):
            cmd = release.guard_command(self.tools)
        cmd[3] = "import sys\n" + CACHE + ALTERNATE + cmd[3]
        self.check_marker(subprocess.run(
            [*cmd, "--lean-path", self.modules, self.tools.lean, "probe"],
            cwd=self.root, capture_output=True, text=True))

    def test_both_source_buffers_checked_before_execution(self) -> None:
        for path in (self.guard, self.lane):
            with self.subTest(file=path.name):
                self.stage()
                path.write_bytes(path.read_bytes() + b"\n")
                result = self.launch()
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stderr.strip(), f"guard source changed: {path}")
                self.assertEqual(result.stdout, "")

    def test_indirect_pool_refused_even_with_same_sources(self) -> None:
        self.stage()
        moved = self.root / "other"
        self.pool.rename(moved)
        self.pool.symlink_to(moved, target_is_directory=True)
        result = self.launch()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("indirect guard source", result.stderr)
        self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()

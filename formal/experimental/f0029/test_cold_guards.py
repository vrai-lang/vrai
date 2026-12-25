"""Exercise the cold compiler boundaries with no real guard or Lean process."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_release as release


class ColdGuards(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.tools = release.Tools(self.root, self.root / "lean",
                                   Path(sys.executable).resolve(), self.root / "rustc")
        pins = {}
        for name in ("lane_lean.py", "lean_guard.py", "lean"):
            path = self.root / name
            path.write_bytes(name.encode())
            pins[name] = release.digest(path)
        self.enterContext(patch.dict(release.PINS["tools"], pins))
        self.compiler = release.B1["compile_library"]
        self.enterContext(patch.dict(self.compiler.__globals__, LANE=pins["lane_lean.py"],
                                    GUARD=pins["lean_guard.py"], COMPILER=pins["lean"]))
        # Terminate at the first process boundary. Even a wrong command cannot run.
        self.launch = self.enterContext(patch.object(
            subprocess, "run", side_effect=subprocess.CalledProcessError(1, "inert stop")))

    def check_command(self, name: str, library: str, extra: list[str]) -> None:
        self.launch.assert_called_once()
        call = self.launch.call_args
        cwd = call.kwargs["cwd"]
        self.assertEqual(cwd.name, "src")
        self.assertTrue(call.kwargs["check"])
        lib = cwd.parent / library
        command = list(map(str, call.args[0]))
        self.assertEqual(command[1:3], ["-IBS", "-c"], "cold builder used direct lane import")
        self.assertEqual(command, [
            str(self.tools.python), "-IBS", "-c", release.BOOTSTRAP.read_text(),
            str(self.tools.lane), release.digest(self.tools.lane),
            release.digest(self.root / "lean_guard.py"), "--lean-path", str(lib), str(self.tools.lean),
            "-j1", "-M16384", *extra, "-o", str(lib / (name + ".olean")), name + ".lean"])

    def test_private_foundation_stops_on_guard_failure(self) -> None:
        def sources(tmp: Path, work: Path) -> dict[str, list[str]]:
            (work / "src").mkdir()
            return {"First": []}

        out = self.root / "release"
        with patch.object(release, "component_tests"), patch.object(release.Tools, "check"), \
                patch.dict(release.BASE["install"].__globals__, sources=sources,
                           toolchain=lambda: self.tools.lean):
            with self.assertRaises(subprocess.CalledProcessError):
                release.build("probe", self.tools, self.root, out)
        self.assertFalse((out / "install").exists())
        self.check_command("First", "modules", [])

    def check_provider(self, commit: str, extra: list[str]) -> None:
        source = b"source marker"
        module = release.B1["Module"]("First", commit, "First.lean",
                                     sha256(source).hexdigest(), "0" * 64)
        out = self.root / "provider"
        with self.assertRaises(subprocess.CalledProcessError):
            self.compiler(out, [module], {"First.lean": source}, self.tools.lane, self.tools.lean)
        self.assertFalse((out / "lib").exists())
        self.check_command("First", "lib", extra)

    def test_provider_preserves_frozen_flags(self) -> None:
        self.check_provider(release.B1["B0"], [])

    def test_provider_preserves_scalar_flags(self) -> None:
        self.check_provider(release.B1["PROVIDER"], ["-s65536", "-DwarningAsError=true"])

    def test_mismatched_builders_rejected_before_use(self) -> None:
        for name in release.BUILDERS:
            with self.subTest(name=name), patch.dict(release.BUILDERS, {name: self.tools.lane}):
                with self.assertRaisesRegex(ValueError, f"unexpected {name} builder"):
                    release.provider(self.tools)
        self.launch.assert_not_called()

    def test_verify_only_never_enters_compilation(self) -> None:
        args = ["build.py", "--repo", str(self.root), "--lane", str(self.tools.lane),
                "--lean", str(self.tools.lean), "--verify-only"]
        main = release.B1["main"]
        with redirect_stdout(StringIO()), patch.object(sys, "argv", args), patch.dict(
                main.__globals__, reconstruct=lambda repo, modules: {}):
            main()
        self.launch.assert_not_called()

    def test_standalone_guard_path_is_unchanged(self) -> None:
        (self.root / "src").mkdir()
        with self.assertRaises(subprocess.CalledProcessError):
            release.BASE["compile_base"](self.root, self.tools.lean, {"First": []}, self.tools.lane)
        self.launch.assert_called_once()
        self.assertEqual(self.launch.call_args.args[0][:4],
                         [sys.executable, "-B", self.tools.lane, "--lean-path"])

    def test_standalone_direct_path_is_unchanged(self) -> None:
        (self.root / "src").mkdir()
        with self.assertRaises(subprocess.CalledProcessError):
            release.BASE["compile_base"](self.root, self.tools.lean, {"First": []})
        self.launch.assert_called_once()
        self.assertEqual(self.launch.call_args.args[0][0], self.tools.lean)
        self.assertEqual(self.launch.call_args.kwargs["env"], {"LEAN_PATH": str(self.root / "modules")})


if __name__ == "__main__":
    unittest.main()

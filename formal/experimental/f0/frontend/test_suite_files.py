"""The targets of each full build, and of a control that shares its builder. `just suite-files-test` in f0."""
import runpy
import shlex
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import suite_files

HERE = Path(__file__).resolve().parent


class Builds(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.targets = self.root / "build_targets"
        self.targets.mkdir()
        target_dir = patch.object(suite_files, "TARGETS", self.targets)
        target_dir.start()
        self.addCleanup(target_dir.stop)

    def test_full_recipe_takes_one_more_module_and_the_partial_build_does_not(self) -> None:
        # Use the real recipe and builder with import-free sources. Only the compiler is a no-op.
        lane = self.root / "v11"
        partial = lane / "controls/generic"
        partial.mkdir(parents=True)
        for file in ("worker_limit.py", "suite_files.py", "v11/build.py", "v11/justfile", "v11/controls/generic/justfile"):
            shutil.copy(HERE / file, self.root / file)

        def goals(directory: Path) -> list[str]:
            command = subprocess.run(["just", "--dry-run", "build", "out", "/usr/bin/true"], cwd=directory,
                                     check=True, text=True, capture_output=True)
            return shlex.split(command.stderr)[5:]

        def built(directory: Path, name: str) -> list[str]:
            out = self.root / name
            subprocess.run(["just", "build", out, "/usr/bin/true"], cwd=directory, check=True, capture_output=True)
            return [path.stem for path in (out / "src").glob("*.lean")]

        original, some = goals(lane), goals(partial)
        for name in [*original, *some, "Additional"]:
            (lane / f"{name}.lean").touch()
        self.assertCountEqual(built(lane, "before"), original)
        (self.targets / "more.toml").write_text('v11 = ["Additional"]')
        self.assertCountEqual(built(lane, "after"), [*original, "Additional"])
        self.assertCountEqual(built(partial, "some"), some)

    def test_one_file_extends_only_the_named_builds(self) -> None:
        for builder in ("v11_cert", "v11_load", "v11_rank", "v11_sym"):
            original = runpy.run_path(str(HERE / builder / "build.py"))["GOALS"]
            self.assertEqual(suite_files.targets(builder, original), original)
            with self.subTest(builder=builder):
                path = self.targets / "more.toml"
                path.write_text(f'{builder} = ["Additional"]')
                self.assertEqual(suite_files.targets(builder, original), [*original, "Additional"])
                self.assertEqual(suite_files.targets("v11", ["Kept"]), ["Kept"])
                path.unlink()

    def test_invalid_unreadable_or_duplicate_goals_stop_the_build(self) -> None:
        (self.targets / "a.toml").write_text('v11 = ["New"]')
        other = self.targets / "b.toml"
        for contents in ("", "?", 'typo = ["Test"]', "v11 = []", 'v11 = "Test"', 'v11 = ["../Test"]',
                         'v11 = ["New"]', 'v11 = ["Original"]', 'v11 = ["A", "A"]'):
            other.write_text(contents)
            with self.subTest(contents=contents), self.assertRaises(ValueError):
                suite_files.targets("v11", ["Original"])
        other.unlink()
        other.symlink_to(self.root / "absent")
        with self.assertRaisesRegex(ValueError, "b.toml"):
            suite_files.targets("v11", ["Original"])

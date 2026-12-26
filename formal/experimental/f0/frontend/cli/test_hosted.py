"""Which jobs a hosted run of the CLI's controls has. `just hosted-test`."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import exercise
import hosted


class Plan(unittest.TestCase):
    def test_without_items_the_run_has_every_check_of_an_induction(self) -> None:
        found = hosted.plan("cli")
        self.assertEqual(found["ranks"], ["controls", "prove"])
        self.assertEqual((*found["groups"], *hosted.RANK), hosted.DEFAULT)
        self.assertLessEqual(set(found["groups"]), hosted.groups())

    def test_only_what_is_asked_for_runs_and_once(self) -> None:
        self.assertEqual(hosted.plan("cli maps rank_prove maps"), dict(groups=["maps"], ranks=["prove"]))

    def test_what_is_no_group_is_refused(self) -> None:
        for run in ("", "maps", "cli nothing", "cli run", "cli job", "cli $(true)", "cli maps;true"):
            with self.subTest(run=run), self.assertRaises(SystemExit):
                hosted.plan(run)


class ExerciseFiles(unittest.TestCase):
    def setUp(self) -> None:
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.root = Path(holder.name) / "exercises"
        self.root.mkdir()
        directory = patch.object(exercise, "EXERCISES", self.root)
        directory.start()
        self.addCleanup(directory.stop)

    def test_one_file_is_selectable_locally_and_hosted_and_runs_before_serial_controls(self) -> None:
        groups, last = exercise.Exercise.groups()
        default = hosted.plan("cli")
        (self.root / "sample.py").write_text("def sample(exercise):\n    exercise.binary.touch()\n")
        extended, serial = exercise.Exercise.groups()
        self.assertEqual(extended[:-1], groups)
        self.assertEqual(extended[-1].__name__, "sample")
        self.assertEqual(serial, last)
        self.assertEqual(hosted.plan("cli"), default)
        self.assertEqual(hosted.plan("cli sample sample"), dict(groups=["sample"], ranks=[]))
        marker = self.root.parent / "ran"
        with patch.dict(os.environ), patch.object(exercise.check, "library", side_effect=lambda lean: Path.home()), \
                patch.object(exercise.check, "compiler", return_value=Path("lean")):
            exercise.main(marker, Path("dump"), ["sample"])
        self.assertTrue(marker.exists())

    def test_a_bad_file_breaks_even_a_selection_of_other_groups(self) -> None:
        for name, text, error in (("cache", "def cache(exercise): pass", ValueError),
                                  ("rank_prove", "def rank_prove(exercise): pass", ValueError),
                                  ("stopped", "raise SystemExit(0)", ValueError),
                                  ("empty", "", ValueError), ("bad", "def bad(", SyntaxError),
                                  ("wrong", "def wrong(): pass", TypeError)):
            path = self.root / f"{name}.py"
            path.write_text(text)
            with self.subTest(name=name), self.assertRaises(error):
                hosted.plan("cli maps")
            path.unlink()
        (self.root / "missing.py").symlink_to(self.root / "absent")
        with self.assertRaisesRegex(ValueError, "missing.py"):
            hosted.plan("cli maps")


if __name__ == "__main__":
    unittest.main()

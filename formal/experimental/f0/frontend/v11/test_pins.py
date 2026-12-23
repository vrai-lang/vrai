"""The digest check must fail on each kind of protected file, and ask nothing about ownership."""
import contextlib
import io
import shutil
import tempfile
import unittest
from pathlib import Path

import pins


class Digests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        # No git repository, so a check that looked at a base commit would fail here.
        self.root = Path(tmp.name)
        for path in [pins.PINS, *pins.protected(pins.ROOT)]:
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(pins.ROOT / path, self.root / path)

    def check(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()):
            pins.digests(self.root)

    def test_unchanged_files_pass_without_a_base_commit(self) -> None:
        self.assertEqual(len(pins.protected(self.root)), 35)
        self.check()
        (self.root / "formal/another_lane.lean").write_text("")
        self.check()

    def test_a_change_to_any_protected_file_is_refused(self) -> None:
        for path in pins.protected(self.root):
            with self.subTest(path):
                file = self.root / path
                text = file.read_bytes()
                file.write_bytes(text + b"\n")
                with self.assertRaisesRegex(SystemExit, file.name):
                    self.check()
                file.unlink()
                with self.assertRaisesRegex(SystemExit, file.name):
                    self.check()
                file.write_bytes(text)


if __name__ == "__main__":
    unittest.main()

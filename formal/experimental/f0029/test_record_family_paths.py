"""Exercise the certified CLI's canonical source requirement without running Lean."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from record_family_cases import fixtures, stalled_case


class RecordFamilyPaths(TestCase):
    def test_generated_sources_under_a_symlinked_temp_directory(self) -> None:
        with TemporaryDirectory() as root:
            directory = Path(root) / "real"
            directory.mkdir()
            alias = Path(root) / "alias"
            alias.symlink_to(directory, target_is_directory=True)

            safe, premature = fixtures(alias)
            for source in (safe, premature, stalled_case(safe.parent)):
                with self.subTest(source=source.name):
                    self.assertEqual(source, source.resolve(strict=True))

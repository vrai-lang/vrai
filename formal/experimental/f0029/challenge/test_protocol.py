"""Pre-disclosure checks use only the public prepared development pair."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from blind import command
from challenge.freeze import HERE, SHEET, sha, verify
from challenge.trial import inputs, source_entry
from record_family_cases import MODEL, fixtures


class ChallengeInputs(unittest.TestCase):
    def test_source_directory_under_spec_changes_the_cli_entry(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve() / "spec" / "source"
            base.mkdir(parents=True)
            safe, bad = fixtures(base)
            self.assertEqual(source_entry(base / "spec.spock"), "source/spec.spock")
            self.assertEqual(source_entry(base.parent / "spec.spock"), "spec.spock")
            with self.assertRaisesRegex(ValueError, "nested spec"):
                inputs(MODEL, "RM", str(safe), sha(safe), str(bad), sha(bad))

    def test_commands_select_automatically(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            safe, bad = fixtures(base)
            family, mutant = inputs(MODEL, "RM", str(safe), sha(safe), str(bad), sha(bad))
            for path, case, suffix in [(safe, family, ["--family", "RM"]), (bad, mutant, [])]:
                self.assertEqual(command(base, path.parent, case), [
                    str(base / "spock"), "check", str(path), "--model", MODEL,
                    "--experimental-certify", *suffix])

    def test_changed_source_rejected_on_either_side(self):
        with TemporaryDirectory() as tmp:
            safe, bad = fixtures(Path(tmp).resolve())
            original = [MODEL, "RM", str(safe), sha(safe), str(bad), sha(bad)]
            for path in (safe, bad):
                changed = path.with_name("edited.spock")
                changed.write_bytes(path.read_bytes() + b"\n")
                args = [str(changed) if v == str(path) else v for v in original]
                with self.assertRaisesRegex(ValueError, "seal mismatch"):
                    inputs(*args)
            with self.assertRaisesRegex(ValueError, "must differ"):
                inputs(*original[:4], *original[2:4])

    def test_wrong_manifest_rejected_before_decoding(self):
        sheet = HERE / "AuthorGuide.md"
        self.assertEqual(sha(sheet), SHEET)
        with self.assertRaisesRegex(ValueError, "unexpected freeze digest"):
            verify(sheet, "0" * 64)

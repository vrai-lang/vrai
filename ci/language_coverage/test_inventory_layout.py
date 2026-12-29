"""Check SETTINGS extraction before and after a temporary source lock refresh."""
from collections import Counter
from contextlib import chdir
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import inventory
from cases import HERE


LOWER = Path("spock/crates/spock_types/src/lower.rs")
LOCK = HERE / "sources.sha256"
PAIR = '    "init",\n    "next",'
PROBE = "layout_probe"


class InventoryLayout(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("spock_types", "spock_syntax", "spock_ir"):
            src = Path("spock/crates") / name / "src"
            shutil.copytree(src, root / src)
        for path in (Path("spock/crates/spock/Cargo.toml"), inventory.TYPES / "Cargo.toml",
                     HERE / "catalog.tsv", HERE / "version.txt", LOCK):
            self.assertFalse(path.is_absolute() or ".." in path.parts)
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, root / path)

        self.enterContext(chdir(root))
        self.entries = (HERE / "catalog.tsv").read_text()
        self.lock = LOCK.read_text()
        self.source = LOWER.read_text()
        self.assertEqual(self.source.count(PAIR), 1)
        self.assertIn("const SETTINGS: &[&str] = &[\n" + PAIR, self.source)
        self.assertNotIn(PROBE, self.source)
        self.assertNotIn(PROBE, self.entries)
        self.original = list(inventory.symbols())
        for key in ("setting.init", "setting.next"):
            self.assertEqual(self.original.count(key), 1)
        self.assertEqual(inventory.fingerprints(), self.lock)
        self.rows = inventory.load_catalog(self.entries, self.original)
        self.assertEqual(inventory.inventory(), self.rows)

    def test_baseline(self):
        settings = [s for s in self.original if s.startswith("setting.")]
        self.assertEqual((len(self.original), len(settings), len(self.rows)), (599, 21, 544))
        self.assertIn("setting.covers", settings)
        print(f"baseline: {len(self.original)} symbols, {len(settings)} settings, {len(self.rows)} rows")

    def change(self, pair: str) -> str:
        before = sha256(LOWER.read_bytes()).hexdigest()
        LOWER.write_text(self.source.replace(PAIR, pair))
        after = sha256(LOWER.read_bytes()).hexdigest()
        self.assertNotEqual(before, after)
        updated = inventory.fingerprints()
        self.assertEqual(updated, self.lock.replace(f"{before}  {LOWER}", f"{after}  {LOWER}"))
        return updated

    def check_unchanged(self, pair: str):
        updated = self.change(pair)
        observed = list(inventory.symbols())
        self.assertEqual(observed, self.original)
        self.assertEqual(inventory.load_catalog(self.entries, observed), self.rows)
        with self.assertRaisesRegex(ValueError, "source drift"):
            inventory.inventory()
        LOCK.write_text(updated)
        self.assertEqual(inventory.inventory(), self.rows)

    def test_packed_existing_settings_preserve_catalog(self):
        self.check_unchanged('    "init", "next",')

    def test_commented_strings_are_ignored(self):
        self.check_unchanged(
            '    "init", // "commented_only",\n'
            '    /* ]; /* nested */\n    "commented_only",\n    */ "next",'
        )

    def check_unmapped(self, pair: str):
        updated = self.change(pair)
        observed = list(inventory.symbols())
        self.assertEqual(Counter(observed), Counter(self.original) + Counter([f"setting.{PROBE}"]))
        reason = f"unmapped Counter({{'setting.{PROBE}': 1}}), stale or repeated Counter()"
        with self.assertRaises(ValueError) as direct:
            inventory.load_catalog(self.entries, observed)
        self.assertEqual(str(direct.exception), reason)
        for state in ("original", "refreshed"):
            if state == "refreshed":
                LOCK.write_text(updated)
            with self.assertRaises(ValueError) as full:
                inventory.inventory()
            self.assertEqual(str(full.exception), reason)
            print(f"{state} lock: {full.exception}")

    def test_same_line_addition_is_unmapped_after_refresh(self):
        self.check_unmapped(f'    "init", "{PROBE}",\n    "next",')

    def test_standalone_addition_is_unmapped(self):
        self.check_unmapped(f'    "init",\n    "{PROBE}",\n    "next",')

    def test_inline_cfg_addition_is_unmapped(self):
        self.check_unmapped(f'    "init", #[cfg(feature = "experimental-ghost-carriers")] "{PROBE}", "next",')

    def test_duplicate_setting_is_rejected(self):
        LOCK.write_text(self.change('    "init", "init", "next",'))
        with self.assertRaisesRegex(ValueError, "duplicate setting init"):
            inventory.inventory()

    def test_unsupported_entry_is_rejected(self):
        LOCK.write_text(self.change('    "init", concat!("layout", "_probe"), "next",'))
        with self.assertRaisesRegex(ValueError, "unsupported SETTINGS entry"):
            inventory.inventory()

    def test_missing_separator_is_rejected(self):
        LOCK.write_text(self.change('    "init" "next",'))
        with self.assertRaisesRegex(ValueError, "expected comma"):
            inventory.inventory()


class OptimizedPython(unittest.TestCase):
    def test_report_requires_corpus_assertions(self):
        result = subprocess.run(["python3", "-B", "-OO", HERE / "report.py"],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 1, result)
        self.assertEqual(result.stdout, "")
        self.assertEqual(result.stderr, "corpus checks require assertions\n")
        print(f"report.py -OO: exit {result.returncode}, {result.stderr.strip()}")


if __name__ == "__main__":
    unittest.main(verbosity=2)

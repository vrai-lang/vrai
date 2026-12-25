#!/usr/bin/env python3
"""Every integration test file of a crate with a merged test program still runs.

spock_engine and spock-cli set `autotests = false`, so Cargo no longer finds a new file under
tests/ by itself. A file left out of both tests/it.rs and Cargo.toml would be skipped silently.
"""

from pathlib import Path
import re
import tomllib
import unittest

CRATES = Path(__file__).resolve().parents[1] / "spock/crates"
MERGED = ("spock", "spock_engine")


class MergedTestPrograms(unittest.TestCase):
    def test_every_test_file_is_a_module_or_a_program(self):
        for name in MERGED:
            with self.subTest(crate=name):
                crate = CRATES / name
                manifest = tomllib.loads((crate / "Cargo.toml").read_text())
                self.assertIs(manifest["package"].get("autotests"), False)
                programs = {t["name"]: t["path"] for t in manifest["test"]}
                self.assertEqual(programs, {n: f"tests/{n}.rs" for n in programs})
                modules = set(re.findall(r"(?m)^mod (\w+);$", (crate / "tests/it.rs").read_text()))
                modules.discard("common")
                files = {p.stem for p in (crate / "tests").glob("*.rs")}
                self.assertEqual(modules & programs.keys(), set(), "listed twice")
                self.assertEqual(files, modules | programs.keys(), "add it to tests/it.rs")
                self.assertEqual(list((crate / "tests").glob("*/main.rs")), [])


if __name__ == "__main__":
    unittest.main()

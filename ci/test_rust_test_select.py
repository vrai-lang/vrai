"""Behavioral tests for fail-safe crate-level Rust test selection."""

from pathlib import Path
import unittest

import rust_test_select as rts


class RustTestSelect(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(".").resolve()
        cls.dir_to_pkg, cls.rev_deps = rts.workspace_graph(cls.root / "spock/Cargo.toml", cls.root)

    def select(self, *paths: str) -> dict[str, str]:
        return rts.select_for_paths(list(paths), self.dir_to_pkg, self.rev_deps)

    def test_spock_cli_only_skips_library_crates_and_smt(self):
        sel = self.select("spock/crates/spock/src/main.rs")
        self.assertEqual(sel["all"], "false")
        self.assertEqual(sel["core_args"], "")
        self.assertEqual(sel["engine_extra"], "false")
        self.assertEqual(sel["smt"], "false")
        self.assertEqual(sel["report"], "false")
        self.assertEqual(sel["cli"], "true")
        self.assertEqual(sel["spock_bin"], "true")
        self.assertEqual(sel["wrong_answers"], "true")
        self.assertEqual(sel["readme"], "true")
        self.assertEqual(sel["plugins"], "true")
        self.assertEqual(sel["need_z3"], "true")

    def test_spock_lint_only_selects_lint_and_cli_not_engine_or_smt(self):
        sel = self.select("spock/crates/spock_lint/src/lib.rs")
        self.assertEqual(sel["all"], "false")
        self.assertEqual(sel["core_args"], "-p spock_lint")
        self.assertEqual(sel["engine_extra"], "false")
        self.assertEqual(sel["smt"], "false")
        self.assertEqual(sel["cli"], "true")

    def test_spock_smt_selects_smt_and_cli_not_engine_extra(self):
        sel = self.select("spock/crates/spock_smt/src/lib.rs")
        self.assertEqual(sel["all"], "false")
        self.assertEqual(sel["smt"], "true")
        self.assertEqual(sel["cli"], "true")
        self.assertEqual(sel["engine_extra"], "false")
        self.assertNotIn("spock_engine", sel["core_args"])

    def test_spock_ir_transitively_selects_downstream_crates(self):
        sel = self.select("spock/crates/spock_ir/src/lib.rs")
        self.assertEqual(sel["all"], "false")
        for crate in ("spock_ir", "spock_types", "spock_engine"):
            self.assertIn(f"-p {crate}", sel["core_args"])
        self.assertEqual(sel["engine_extra"], "true")
        self.assertEqual(sel["smt"], "true")
        self.assertEqual(sel["cli"], "true")

    def test_spock_migrate_tests_run_when_it_or_a_dependency_changes(self):
        for crate in ("spock_migrate", "spock_syntax", "spock_types", "spock_engine", "spock_ir"):
            with self.subTest(changed=crate):
                sel = self.select(f"spock/crates/{crate}/src/lib.rs")
                self.assertIn("-p spock_migrate", sel["core_args"])
        for crate in ("spock_migrate", "spock_smt", "spock_trace"):
            with self.subTest(changed=crate):
                sel = self.select(f"spock/crates/{crate}/src/lib.rs")
                self.assertEqual("-p spock_migrate" in sel["core_args"], crate == "spock_migrate")
        self.assertIn("-p spock_migrate", rts.all_selected("push")["core_args"])

    def test_plugins_change_selects_plugins_and_spock_bin_not_smt(self):
        sel = self.select("spock/plugins/pypi/spock-trace/src/spock_trace/__init__.py")
        self.assertEqual(sel["all"], "false")
        self.assertEqual(sel["core_args"], "")
        self.assertEqual(sel["plugins"], "true")
        self.assertEqual(sel["spock_bin"], "true")
        self.assertEqual(sel["smt"], "false")
        self.assertEqual(sel["engine_extra"], "false")
        self.assertEqual(sel["cli"], "false")

    def test_readme_only_selects_readme_and_spock_bin_only(self):
        sel = self.select("README.md")
        self.assertEqual(sel["all"], "false")
        self.assertEqual(sel["core_args"], "")
        self.assertEqual(sel["readme"], "true")
        self.assertEqual(sel["spock_bin"], "true")
        self.assertEqual(sel["plugins"], "false")
        self.assertEqual(sel["wrong_answers"], "false")
        self.assertEqual(sel["smt"], "false")

    def test_fail_open_on_manifests_corpus_and_infra_files(self):
        for path in (
            "spock/Cargo.toml",
            "spock/Cargo.lock",
            "spock/crates/spock_engine/Cargo.toml",
            "spock/specs/ewd998.spock",
            "justfile",
            ".github/workflows/spock.yml",
            "ci/proof_certs.sh",
            "unknown/top_level.txt",
        ):
            with self.subTest(path=path):
                sel = self.select(path)
                self.assertEqual(sel["all"], "true", path)
                self.assertEqual(sel["smt"], "true")
                self.assertEqual(sel["cli"], "true")
                self.assertEqual(sel["engine_extra"], "true")

    def test_fail_open_on_empty_or_non_rust_only_diff(self):
        self.assertEqual(self.select()["all"], "true")
        self.assertEqual(self.select("docs/STATUS.md")["all"], "true")

    def test_cross_crate_fixtures_fail_open(self):
        for path in (
            "spock/crates/spock/tests/fixtures/init_nonempty/mixed.spock",
            "spock/crates/spock/tests/fixtures/unchecked.spock",
            "spock/crates/spock/tests/fixtures/ewd998_trace/log.jsonl",
            "spock/crates/spock/tests/fixtures/lint_models.spock",
        ):
            with self.subTest(path=path):
                sel = self.select(path)
                self.assertEqual(sel["all"], "true", path)
                self.assertEqual(sel["smt"], "true")

    def test_formal_read_by_rust_tests_fails_open(self):
        for formal_path in (
            "formal/experimental/deadlock/halt.spock",
            "formal/experimental/f0/frontend/v11/Main.lean",
        ):
            with self.subTest(path=formal_path):
                sel = self.select("README.md", formal_path)
                self.assertEqual(sel["all"], "true", formal_path)
                self.assertEqual(sel["cli"], "true")

    def test_scanned_cross_crate_fixture_reads_never_bypass_selection(self):
        import re
        ref_re = re.compile(r'["/]((?:\.\./)+)(spock/tests/fixtures/[^"]+|formal/[^"]+)')
        for rs in (self.root / "spock/crates").rglob("*.rs"):
            text = rs.read_text(errors="replace")
            for m in ref_re.finditer(text):
                target = m.group(2)
                rel = f"spock/crates/{target}" if target.startswith("spock/") else target
                with self.subTest(source=str(rs.relative_to(self.root)), target=rel):
                    sel = self.select("README.md", rel)
                    self.assertEqual(sel["all"], "true", f"{rs} reads {rel}")


if __name__ == "__main__":
    unittest.main()

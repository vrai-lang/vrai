#!/usr/bin/env python3
"""Unit and real-Lean fail-closed verification tests for cache_build.py."""
from __future__ import annotations

import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest

import cache_build as cb

sys.path.insert(0, str(cb.F0_DIR / "frontend/v11"))
import p1  # noqa: E402


class CacheBuildUnitTests(unittest.TestCase):
    def test_layers_resolve_all_sources(self) -> None:
        for name in cb.LAYERS:
            mods = cb.resolve_layer(name)
            self.assertGreater(len(mods), 0, name)
            self.assertIn("Surface/Syntax", mods)
            self.assertIn("B0V1Inventory", mods)

    def assert_closed(self, name: str, mods: dict[str, Path]) -> None:
        """Every import that has a source in some group directory must be in the list itself."""
        local = {("Surface/" if rel.endswith("/Surface") else "") + path.stem
                 for groups in cb._GROUPS.values() for rel, _ in groups
                 for path in (cb.F0_DIR / rel).glob("*.lean")}
        missing = {f"{mod} imports {need}" for mod, src in mods.items()
                   for need in cb.parse_local_imports(src.read_text(), local) if need not in mods}
        self.assertEqual(missing, set(), name)

    def test_layers_are_closed_under_imports(self) -> None:
        for name in cb.LAYERS:
            with self.subTest(name):
                self.assert_closed(name, cb.resolve_layer(name))
        lacking = cb.resolve_layer("cli")
        del lacking["V11Admit"]
        with self.assertRaisesRegex(AssertionError, "V11System imports V11Admit"):
            self.assert_closed("cli without V11Admit", lacking)

    def test_merge_and_review_layers_include_every_p1_source(self) -> None:
        # Both merge-main's v11 build and the CLI review index run all of p1.py.
        # The deadline inventory also checks a nested seal outside LISTS.
        goals = set(p1.LISTS).union(p1.DUE_GOALS)
        required = {module.replace(".", "/"): p1.locate(module, deadline=goal in p1.DUE_GOALS)
                    for goal in goals for module in p1.closure([goal])}
        for layer in ("v11", "cli"):
            with self.subTest(layer=layer):
                sources = cb.resolve_layer(layer)
                self.assertEqual(required.items() - sources.items(), set())

    def test_cli_library_is_closed_and_agrees_with_the_cli_layer(self) -> None:
        sources = runpy.run_path(str(cb.F0_DIR / "frontend/cli/check.py"))["SOURCES"]
        library = {name: path.resolve() for name, path in sources.items()}
        self.assert_closed("check.py", library)
        self.assertLessEqual(library.items(), cb.resolve_layer("cli").items())

    def test_parse_local_imports_filters_known(self) -> None:
        src = "import Surface.Syntax\nimport Lean.Elab.Command\nimport ScopeIdentity\n"
        known = {"Surface/Syntax", "ScopeIdentity", "SemValue"}
        self.assertEqual(cb.parse_local_imports(src, known), ["ScopeIdentity", "Surface/Syntax"])

    def test_key_changes_with_dep_or_flag(self) -> None:
        k1 = cb.compute_module_key("leanA", ["-j1", "-M4096"], "Mod", "src1", {"Dep": "d1"})
        k2 = cb.compute_module_key("leanA", ["-j1", "-M4096"], "Mod", "src1", {"Dep": "d2"})
        k3 = cb.compute_module_key("leanA", ["-j1", "-M8192"], "Mod", "src1", {"Dep": "d1"})
        k4 = cb.compute_module_key("leanB", ["-j1", "-M4096"], "Mod", "src1", {"Dep": "d1"})
        k5 = cb.compute_module_key("leanA", ["-j1", "-M4096"], "Mod", "src1", {"Dep": "d1"}, {"cert.json": "c1"})
        k6 = cb.compute_module_key("leanA", ["-j1", "-M4096"], "Mod", "src1", {"Dep": "d1"}, {"cert.json": "c2"})
        self.assertEqual(len({k1, k2, k3, k4, k5, k6}), 6)

    def test_header_imports_misses_none_and_stops_at_the_first_command(self) -> None:
        text = ("/- import No /- nested -/ -/ module\npublic import A.B import all C\n"
                "meta import D -- import No\nimport E--x\n/-! import No -/\ndef x := 1\nimport No\n")
        self.assertEqual(cb.header_imports(text), ["A.B", "C", "D", "E"])
        for unread in ("import «A»\n", "import\n", "/- import A\n"):
            with self.subTest(unread), self.assertRaises(cb.CacheError):
                cb.header_imports(unread)

    def test_toolchain_digest_covers_the_libraries_behind_the_launcher(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            parts = {name: root / name for name in ("bin/lean", "lib/libc++.so.1", "lib/lean/libleanshared.so",
                                                    "lib/lean/Init/Core.olean", "lib/lean/Init/Core.olean.private")}
            for path in parts.values():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"one")
            seen = {cb.toolchain_sha256(root / "bin/lean")}
            for name, path in parts.items():
                for memo in (None, root / "memo"):
                    self.assertIn(cb.toolchain_sha256(root / "bin/lean", memo), seen)
                path.write_bytes(b"two")  # the same size, so only the content and the times change
                changed = cb.toolchain_sha256(root / "bin/lean")
                self.assertNotIn(changed, seen, name)
                self.assertEqual(cb.toolchain_sha256(root / "bin/lean", root / "memo"), changed, name)
                seen.add(changed)

    def test_goals_take_only_what_they_need(self) -> None:
        layer = cb.resolve_layer("v11-sym")
        needed = cb.import_closure(layer, ["SymInduct"])
        self.assert_closed("SymInduct", needed)
        self.assertNotIn("SymHint", needed)
        with self.assertRaises(cb.CacheError):
            cb.import_closure(layer, ["Nowhere"])


class CacheBuildIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean = cb.resolve_lean()
        cls.tmp_root = Path(tempfile.mkdtemp(prefix="vrai-cache-test-")).resolve()
        cls.cache = cls.tmp_root / "cache"

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp_root, ignore_errors=True)

    def test_cold_warm_partial_invalidation_and_fail_closed_controls(self) -> None:
        # 1. Cold build of `base` layer (13 shared modules) into fresh out1.
        out1 = self.tmp_root / "cold"
        cold = cb.build_layer(
            out=out1,
            layer="base",
            lean=self.lean,
            cache_dir=self.cache,
            workers=4,
            verbose=False,
        )
        self.assertEqual(cold.hits, 0)
        self.assertEqual(cold.misses, cold.total)
        seal1 = cb.verify_out(out1)
        self.assertEqual(len(seal1["modules"]), cold.total)

        # 2. Warm build into a completely separate directory out2: 100% cache hits.
        out2 = self.tmp_root / "warm"
        warm = cb.build_layer(
            out=out2,
            layer="base",
            lean=self.lean,
            cache_dir=self.cache,
            workers=4,
            verbose=False,
        )
        self.assertEqual(warm.hits, warm.total)
        self.assertEqual(warm.misses, 0)
        cb.verify_out(out2)
        self.assertEqual((out1 / "SHA256SUMS").read_text(), (out2 / "SHA256SUMS").read_text())
        print(
            f"\n[benchmark base ({cold.total} modules)] cold={cold.elapsed_s:.2f}s -> "
            f"warm={warm.elapsed_s:.2f}s ({cold.elapsed_s / max(warm.elapsed_s, 1e-6):.1f}x)",
            flush=True,
        )

        # 3. Partial invalidation: add a clean leaf module on top of cached `base`.
        leaf_dir = self.tmp_root / "extra"
        leaf_dir.mkdir()
        clean_leaf = leaf_dir / "CleanLeaf.lean"
        clean_leaf.write_text(
            "import SemValue\n"
            "def helperConst : Nat := 42\n"
            "theorem clean_thm : helperConst = 42 := rfl\n"
        )
        out3 = self.tmp_root / "with-leaf"
        partial = cb.build_layer(
            out=out3,
            layer="base",
            lean=self.lean,
            cache_dir=self.cache,
            extra=[f"CleanLeaf={clean_leaf}"],
            workers=4,
            verbose=False,
        )
        self.assertEqual(partial.hits, cold.total)
        self.assertEqual(partial.misses, 1)
        cb.verify_out(out3)

        # 4. B0V1Inventory audit: passes on clean theorem, fails on banned constant & sorryAx.
        audit_log = cb.audit_theorem(
            lib=out3 / "lib",
            imports=["CleanLeaf"],
            root="clean_thm",
            expected=["helperConst"],
            banned=["SemValue"],
            lean=self.lean,
        )
        self.assertIn("(0 banned)", audit_log)

        with self.assertRaises(cb.CacheError) as banned_err:
            cb.audit_theorem(
                lib=out3 / "lib",
                imports=["CleanLeaf"],
                root="clean_thm",
                banned=["helperConst"],
                lean=self.lean,
            )
        self.assertIn("banned constant helperConst", str(banned_err.exception))

        sorry_leaf = leaf_dir / "SorryLeaf.lean"
        sorry_leaf.write_text(
            "import SemValue\n"
            "axiom badAxiom : False\n"
            "theorem bad_thm : 1 = 2 := False.elim badAxiom\n"
        )
        out_sorry = self.tmp_root / "with-sorry"
        sorry_build = cb.build_layer(
            out=out_sorry,
            layer="base",
            lean=self.lean,
            cache_dir=self.cache,
            extra=[f"SorryLeaf={sorry_leaf}"],
            workers=4,
            verbose=False,
        )
        self.assertEqual(sorry_build.hits, cold.total)
        self.assertEqual(sorry_build.misses, 1)
        with self.assertRaises(cb.CacheError) as axiom_err:
            cb.audit_theorem(
                lib=out_sorry / "lib",
                imports=["SorryLeaf"],
                root="bad_thm",
                lean=self.lean,
            )
        self.assertIn("unexpected axiom badAxiom", str(axiom_err.exception))

        # 5. Fail-closed verification negative controls on out2.
        # 5a. Stray file in out2/lib -> verify_out must reject.
        stray = out2 / "lib" / "Stray.olean"
        stray.write_bytes(b"stray")
        with self.assertRaises(cb.CacheError):
            cb.verify_out(out2)
        stray.unlink()

        # 5b. Tampered olean in out2/lib -> verify_out must reject.
        orig_bytes = (out2 / "lib" / "ScopeIdentity.olean").read_bytes()
        (out2 / "lib" / "ScopeIdentity.olean").write_bytes(orig_bytes + b"X")
        with self.assertRaises(cb.CacheError):
            cb.verify_out(out2)
        (out2 / "lib" / "ScopeIdentity.olean").write_bytes(orig_bytes)
        cb.verify_out(out2)

        # 5c. Symlink inside out2/lib -> verify_out must reject.
        sym = out2 / "lib" / "Link.olean"
        os.symlink(out2 / "lib" / "ScopeIdentity.olean", sym)
        with self.assertRaises(cb.CacheError):
            cb.verify_out(out2)
        sym.unlink()

        # 6. Fail-closed cache tamper test: corrupt one cached .olean and confirm build refuses.
        bad_cache = self.tmp_root / "bad-cache"
        shutil.copytree(self.cache, bad_cache)
        scope_key = seal1["modules"]["ScopeIdentity"]["key"]
        cached_olean = bad_cache / scope_key / "module.olean"
        cached_olean.write_bytes(cached_olean.read_bytes() + b"corrupt")
        with self.assertRaises(cb.CacheError) as cache_err:
            cb.build_layer(
                out=self.tmp_root / "should-fail",
                layer="base",
                lean=self.lean,
                cache_dir=bad_cache,
                workers=4,
                verbose=False,
            )
        self.assertIn("digest mismatch", str(cache_err.exception))


class TestSelectAndAuditCache(unittest.TestCase):
    def test_writer_edit_selects_request_but_not_release(self):
        # The request reader depends on SymHint via Probe. The release gate must stay independent.
        sel = cb.select_affected(
            layer="cli",
            changed_paths=["formal/experimental/f0/frontend/v11_sym/SymHint.lean"],
        )
        self.assertFalse(sel["all"])
        self.assertIn("SymHint", sel["modules"])
        self.assertIn("KeyRequest", sel["modules"])
        self.assertNotIn("Release", sel["modules"])
        self.assertNotIn("Surface/Syntax", sel["modules"])
        self.assertNotIn("V11Float", sel["modules"])
        self.assertLess(len(sel["modules"]), sel["total"])

    def test_mid_layer_edit_selects_transitive_reverse_closure(self):
        sel = cb.select_affected(
            layer="v11",
            changed_paths=["formal/experimental/f0/frontend/v11/V11Float.lean"],
        )
        self.assertFalse(sel["all"])
        self.assertIn("V11Float", sel["modules"])
        self.assertIn("V11FloatRound", sel["modules"])
        self.assertIn("V11Core", sel["modules"])
        self.assertNotIn("Surface/Syntax", sel["modules"])

    def test_non_lean_or_unknown_file_fails_open_to_all(self):
        for path in ("formal/Surface/lean-toolchain", "formal/experimental/f0/cache_build.py", "spock/crates/spock_types/src/lib.rs"):
            with self.subTest(path=path):
                sel = cb.select_affected(layer="base", changed_paths=[path])
                self.assertTrue(sel["all"])
                self.assertEqual(len(sel["modules"]), sel["total"])

    def test_unrelated_f0_layer_file_selects_nothing_in_base(self):
        sel = cb.select_affected(
            layer="base",
            changed_paths=["formal/experimental/f0/frontend/v11/V11Float.lean"],
        )
        self.assertFalse(sel["all"])
        self.assertEqual(sel["modules"], [])

    def test_audit_key_changes_when_olean_params_or_template_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_bin = root / "lean"
            lean_bin.write_bytes(b"lean-v1")
            lib = root / "lib"
            lib.mkdir()
            (lib / "B0V1Inventory.olean").write_bytes(b"b0-v1")
            (lib / "Mod.olean").write_bytes(b"mod-v1")
            k1 = cb.compute_audit_key(
                lean_sha256=cb.sha256_file(lean_bin),
                flags=["-j1"],
                imports=["Mod"],
                root="my_thm",
                expected=["a"],
                banned=[],
                banned_imports=[],
                leaf_src="run_cmd runAudit -- v1",
                lib=lib,
            )
            k2 = cb.compute_audit_key(
                lean_sha256=cb.sha256_file(lean_bin),
                flags=["-j1"],
                imports=["Mod"],
                root="my_thm",
                expected=["a"],
                banned=["bad"],
                banned_imports=[],
                leaf_src="run_cmd runAudit -- v1",
                lib=lib,
            )
            k3 = cb.compute_audit_key(
                lean_sha256=cb.sha256_file(lean_bin),
                flags=["-j1"],
                imports=["Mod"],
                root="my_thm",
                expected=["a"],
                banned=[],
                banned_imports=[],
                leaf_src="run_cmd runAudit -- v2",
                lib=lib,
            )
            self.assertNotEqual(k1, k2)
            self.assertNotEqual(k1, k3)
            (lib / "Mod.olean").write_bytes(b"mod-v2")
            k4 = cb.compute_audit_key(
                lean_sha256=cb.sha256_file(lean_bin),
                flags=["-j1"],
                imports=["Mod"],
                root="my_thm",
                expected=["a"],
                banned=[],
                banned_imports=[],
                leaf_src="run_cmd runAudit -- v1",
                lib=lib,
            )
            self.assertNotEqual(k1, k4)

    def test_audit_cache_fails_closed_on_corrupt_json_or_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_bin = root / "lean"
            lean_bin.write_bytes(b"lean-v1")
            lib = root / "lib"
            lib.mkdir()
            (lib / "B0V1Inventory.olean").write_bytes(b"b0-v1")
            (lib / "Mod.olean").write_bytes(b"mod-v1")
            cache_dir = root / "cache"
            (cache_dir / "audits").mkdir(parents=True)
            # Symlink inside cache_dir must fail closed.
            os.symlink(lean_bin, cache_dir / "audits" / "evil.json")
            with self.assertRaises(cb.CacheError):
                cb.audit_theorem(
                    lib=lib,
                    imports=["Mod"],
                    root="my_thm",
                    lean=lean_bin,
                    cache_dir=cache_dir,
                )


if __name__ == "__main__":
    unittest.main(verbosity=2)

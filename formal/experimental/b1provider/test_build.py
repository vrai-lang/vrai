"""Lightweight tests. No guard, compiler, runtime packet or installed object needed."""

from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

import build

REPO = build.HERE.parents[2]


class SourceTests(unittest.TestCase):
    def test_closed_order_from_both_reviewed_leaves(self) -> None:
        modules = build.inventory()
        sources = build.reconstruct(REPO, modules)
        edges: dict[str, set[str]] = {}
        # A sanity check for these exact import headers. Compilation and the
        # emitter's compiled dependency walk remain authoritative.
        units = [(m.module, sources[m.stem + ".lean"]) for m in modules]
        units.extend((Path(file).stem, (build.HERE / file).read_bytes()) for file in build.LEAVES)
        for name, data in units:
            deps = {dep for dep in re.findall(rb"^(?:public |private |meta )*import (\S+)",
                                               data, re.MULTILINE)
                    if dep.split(b".")[0] not in (b"Init", b"Std", b"Lean")}
            children = {dep.decode() for dep in deps}
            self.assertFalse(children - edges.keys(), f"unavailable imports in {name}: {children}")
            self.assertNotIn(name, edges)
            self.assertFalse((name + ".").startswith(("Pipeline.Surface.Tr.", "Pipeline.Surface.Verify.")))
            edges[name] = children
        seen = set()
        todo = ["B1Emit"]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(edges[name])
        self.assertEqual(seen, edges.keys())

    def test_missing_overlay_stops_source_resolution(self) -> None:
        mod = build.inventory()[0]
        with self.assertRaisesRegex(ValueError, "missing source blob"):
            build.reconstruct(REPO, [replace(mod, path=mod.path + ".missing")])

    def test_crossed_real_sources_fail_even_with_valid_git_paths(self) -> None:
        first, second = build.inventory()[:2]
        with self.assertRaisesRegex(ValueError, "expected .* got"):
            build.reconstruct(REPO, [replace(first, commit=second.commit, path=second.path)])


class TreeTests(unittest.TestCase):
    def test_bad_source_leaves_no_library_and_cannot_resume(self) -> None:
        module = build.inventory()[0]
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "attempt"
            sources = {module.stem + ".lean": b"changed"}
            # Source verification must fail before either tool is opened.
            with self.assertRaisesRegex(ValueError, "expected .* got"):
                build.compile_library(root, [module], sources, root / "lane", root / "lean")
            self.assertEqual(list(root.iterdir()), [])
            with self.assertRaises(FileExistsError):
                build.compile_library(root, [module], sources, root / "lane", root / "lean")

    def test_wrong_missing_surplus_and_indirect_objects(self) -> None:
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            obj = root / "Field" / "Read.olean"
            obj.parent.mkdir()
            obj.write_bytes(b"reference")
            pins = {"Field/Read.olean": sha256(obj.read_bytes()).hexdigest()}
            build.check_tree(root, pins)
            obj.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "expected .* got"):
                build.check_tree(root, pins)
            obj.unlink()
            with self.assertRaisesRegex(ValueError, "missing members"):
                build.check_tree(root, pins)
            obj.write_bytes(b"reference")
            (root / "B1Provider.olean").write_bytes(b"stale")
            with self.assertRaisesRegex(ValueError, "unexpected member"):
                build.check_tree(root, pins)
            (root / "B1Provider.olean").unlink()
            (root / "alias").symlink_to(obj.parent)
            with self.assertRaisesRegex(ValueError, "indirect member"):
                build.check_tree(root, pins)


if __name__ == "__main__":
    unittest.main()

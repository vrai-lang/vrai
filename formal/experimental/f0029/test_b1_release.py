"""Build-free CP3 controls. Never dispatch a model or invoke a compiler."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_release as release


class StageTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve()
        self.checker = self.root / "checker"
        self.checker.mkdir()
        self.tools = release.Tools(self.root, self.root / "lean",
                                   Path(sys.executable).resolve(), self.root / "rustc")

    def manifest(self) -> str:
        destination = self.checker / "b1"
        destination.mkdir()
        for leaf in release.PINS["leaves"]:
            source = release.SELECTOR if leaf == "B1Select.lean" else release.PROVIDER / leaf
            (destination / leaf).write_bytes(source.read_bytes())
        hashes = {"b1/" + key: pin for key, pin in release.PINS["leaves"].items()}
        hashes[str(self.tools.python)] = release.digest(self.tools.python)
        manifest = self.checker / "manifest.json"
        manifest.write_text(json.dumps(dict(python=str(self.tools.python), hashes=hashes)))
        seal = release.digest(manifest)
        (self.root / "seal").write_text(seal + "\n")
        release.checked_manifest(self.root, seal)
        return seal

    def test_missing_or_changed_shared_guard(self) -> None:
        for name in ("lane_lean.py", "lean_guard.py"):
            guard = self.root / name
            pin = release.PINS["tools"][name]
            with self.assertRaisesRegex(ValueError, "missing or indirect"):
                release.provisioned(guard, guard, pin)
            guard.write_bytes(b"unreviewed")
            with self.assertRaisesRegex(ValueError, "expected"):
                release.provisioned(guard, guard, pin)

    def test_identical_bytes_cannot_move_admission_to_another_pool(self) -> None:
        # Non-executable markers. Never copy or modify the Ops guard pair.
        here = self.root / "pool"
        there = self.root / "elsewhere"
        here.mkdir()
        there.mkdir()
        alias = self.root / "alias"
        alias.symlink_to(there, target_is_directory=True)
        for name in ("lane_lean.py", "lean_guard.py"):
            for pool in (here, there):
                (pool / name).write_bytes(b"marker")
            pin = release.digest(here / name)
            release.provisioned(here / name, here / name, pin)
            with self.assertRaisesRegex(ValueError, "crossed"):
                release.provisioned(there / name, here / name, pin)
            with self.assertRaisesRegex(ValueError, "indirect"):
                release.provisioned(alias / name, alias / name, pin)

    def test_indirect_leaf_even_with_identical_bytes(self) -> None:
        seal = self.manifest()
        leaf = self.checker / "b1/B1Select.lean"
        leaf.unlink()
        leaf.symlink_to(release.SELECTOR)
        with self.assertRaisesRegex(ValueError, "indirect member"):
            release.checked_manifest(self.root, seal)

    def test_unlisted_module(self) -> None:
        seal = self.manifest()
        (self.checker / "b1/B1Provider.olean").touch()
        with self.assertRaisesRegex(ValueError, "unexpected member"):
            release.checked_manifest(self.root, seal)

    def test_wrong_leaf(self) -> None:
        seal = self.manifest()
        (self.checker / "b1/B1Emit.lean").write_bytes(release.SELECTOR.read_bytes())
        with self.assertRaisesRegex(ValueError, "B1Emit.lean"):
            release.checked_manifest(self.root, seal)

    def test_old_checker_cannot_identify_combined_installation(self) -> None:
        with self.assertRaisesRegex(ValueError, "inherited foundation seal"):
            release.validate_install("unused", self.tools, self.root, self.root,
                                     release.PINS["foundation_manifest"])

    def test_compiler_dependency_must_match_installed_binary_and_seal(self) -> None:
        deps = self.root / "gate/deps"
        deps.mkdir(parents=True)
        cli = self.root / "spock"
        cli.write_bytes(b"same executable")
        binary = deps / "spock-0123"
        binary.write_bytes(cli.read_bytes())
        seal = self.manifest()
        record = binary.with_suffix(".d")
        record.write_text(f"# env-dep:VRAI_B3_SEAL={seal}\n")
        self.assertEqual(release.compiler_record(self.root, cli, seal),
                         sha256(record.read_bytes()).hexdigest())
        with self.assertRaisesRegex(ValueError, "compiled CLI"):
            release.compiler_record(self.root, cli, release.PINS["foundation_manifest"])
        cli.write_bytes(b"different executable")
        with self.assertRaisesRegex(ValueError, "compiled CLI"):
            release.compiler_record(self.root, cli, seal)

    def test_old_route_cannot_search_provider_library(self) -> None:
        wrapper = self.checker / "guarded-lean"
        wrapper.write_bytes(release.launcher(self.tools))
        wrapper.chmod(0o700)
        result = subprocess.run([wrapper], cwd=self.root, capture_output=True,
                                env={"LEAN_PATH": str(self.checker / "b1/lib")})
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stderr, b"unsealed module path\n")


if __name__ == "__main__":
    unittest.main()

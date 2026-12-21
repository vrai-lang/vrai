"""The checker probe compares Git objects and untrusted evidence, without building Lean."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from checker_probe import Observation, compare, observe
from inventory import InventoryError, canonical


class CheckerProbe(unittest.TestCase):
    def setUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.receipt = Path(temp.name) / "receipt.json"
        self.repo = Path(temp.name) / "repo"
        self.repo.mkdir()
        self.git("init", "-q")
        for path in (".github/workflows/strict-acceptance.yml", "ci/baseline/justfile",
                     "formal/experimental/f0029/rust_search_stage.py", "formal/experimental/f0029/b3.just",
                     "formal/TypedTLA/lean-toolchain", "formal/experimental/semantics/SemValue.lean"):
            dest = self.repo / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(path)
        self.base = self.commit()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def commit(self) -> str:
        self.git("add", "-A")
        self.git("-c", "user.name=Josh Vera", "-c", "user.email=josh@joshvera.com",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def sample(self, revision: str, image: str = "ubuntu-24.04-x64-20261129.29.1",
               **changes: str) -> Observation:
        pins = dict(checker="a" * 64, exporter="b" * 64, spock="c" * 64)
        install = dict(built_from=revision, lean="d" * 64, python="e" * 64, sources="f" * 64)
        for field, value in changes.items():
            (pins if field in pins else install)[field] = value
        self.receipt.write_bytes(canonical(dict(session=dict(revision=revision), installation=dict(install, pins=pins))))
        return observe(self.repo, self.receipt, image)

    def test_shard_weights_can_match_but_cannot_authorize_reuse(self) -> None:
        (self.repo / "ci/baseline/hosted-times.json").write_text('{"slot":10}')
        result = compare(self.sample(self.base), self.sample(self.commit(), spock="0" * 64))
        self.assertTrue(result["same_inputs_observed"])
        self.assertTrue(result["same_checker"])
        self.assertFalse(result["same_spock"])
        self.assertFalse(result["reuse_authorized"])

    def test_each_tracked_build_change_invalidates_even_with_unchanged_receipt_pins(self) -> None:
        previous = self.sample(self.base)
        for path in ("formal/experimental/semantics/SemValue.lean", "formal/TypedTLA/lean-toolchain",
                     ".github/workflows/strict-acceptance.yml", "formal/experimental/f0029/b3.just",
                     "formal/experimental/f0029/rust_search_stage.py", "ci/baseline/justfile",
                     "formal/file\nwith\ttabs.md", ".gitattributes"):
            with self.subTest(path=path):
                (self.repo / path).write_text("changed")
                current = self.sample(self.commit())
                self.assertNotEqual(previous.key, current.key)
                previous = current

    def test_rename_mode_and_deletion_change_key(self) -> None:
        path = self.repo / "formal/experimental/semantics/SemValue.lean"
        renamed = path.rename(path.with_name("Other.lean"))
        first = self.sample(self.commit())
        self.assertNotEqual(first.key, self.sample(self.base).key)
        renamed.chmod(0o755)
        second = self.sample(self.commit())
        self.assertNotEqual(first.key, second.key)
        renamed.unlink()
        self.assertNotEqual(second.key, self.sample(self.commit()).key)

    def test_indirect_weights_are_rejected(self) -> None:
        (self.repo / "ci/baseline/hosted-times.json").symlink_to("justfile")
        with self.assertRaisesRegex(InventoryError, "indirect"):
            self.sample(self.commit())

    def test_environment_and_reviewed_closure_are_inputs(self) -> None:
        base = self.sample(self.base)
        other_image = self.sample(self.base, image="ubuntu-24.04-x64-20261129.29.2")
        self.assertNotEqual(base.key, other_image.key)
        for field in ("lean", "python", "sources"):
            with self.subTest(field=field):
                self.assertNotEqual(base.key, self.sample(self.base, **{field: "0" * 64}).key)

    def test_unversioned_image_cannot_establish_input_equivalence(self) -> None:
        with self.assertRaisesRegex(InventoryError, "image"):
            self.sample(self.base, image="ubuntu-24.04")

    def test_conflicting_output_is_visible(self) -> None:
        result = compare(self.sample(self.base), self.sample(self.base, checker="0" * 64))
        self.assertTrue(result["conflicting_checker"])
        self.assertFalse(result["reuse_authorized"])

    def test_malformed_and_inconsistent_receipts_are_rejected(self) -> None:
        for field in ("built_from", "checker", "image"):
            with self.subTest(field=field), self.assertRaises(InventoryError):
                self.sample(self.base, **{field: ""})

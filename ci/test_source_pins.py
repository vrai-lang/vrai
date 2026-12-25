"""The strict installation refuses sources whose recorded digests are stale.

Its workflow runs after a merge, and only when the push touches its inputs, so compare the
digests on every pull request. This stages the sources the way b3-install does, without Lean.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
F0029 = ROOT / "ci/experimental/f0029"
MANIFESTS = ("sources.sha256", "anchor.sha256")


def check(directory: Path) -> None:
    """Check the manifests in `directory` against the files of this checkout."""
    stale = []
    for manifest in MANIFESTS:
        rows = (directory / manifest).read_text().splitlines()
        if not rows:
            raise ValueError(f"{manifest} has no rows")
        for row in rows:
            digest, name = row.split("  ")
            path = ROOT / name
            if not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
                stale.append(f"{manifest}: {name}")
    if stale:
        raise ValueError(f"these files changed; record their new digests: {stale}")
    # What `gate.py --sources` runs: every file it uses is pinned and every pin is used.
    gate = runpy.run_path(str(F0029 / "gate.py"))
    gate["stage"].__globals__["HERE"] = directory
    with TemporaryDirectory() as tmp:
        gate["stage"](Path(tmp).resolve())


class SourcePins(unittest.TestCase):
    def copied_manifests(self) -> Path:
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return Path(shutil.copytree(F0029, Path(tmp.name).resolve() / "f0029"))

    def test_manifests(self) -> None:
        check(F0029)

    def test_an_empty_manifest_is_refused(self) -> None:
        for manifest in MANIFESTS:
            with self.subTest(manifest):
                copy = self.copied_manifests()
                (copy / manifest).write_text("")
                with self.assertRaisesRegex(ValueError, f"{manifest} has no rows"):
                    check(copy)

    def test_a_dropped_row_is_refused(self) -> None:
        copy = self.copied_manifests()
        rows = (copy / "sources.sha256").read_text().splitlines(keepends=True)
        kept = [row for row in rows if not row.endswith("/Surface/Tr/Accept.lean\n")]
        self.assertEqual(len(kept), len(rows) - 1)
        (copy / "sources.sha256").write_text("".join(kept))
        with self.assertRaisesRegex(ValueError, "unreviewed source|pin inventory differs"):
            check(copy)

    def test_reviewed_consumer_sources(self) -> None:
        # PIN and SOURCE_PIN in rust_search_stage.py each hash a whole staged tree.
        stage = runpy.run_path(str(ROOT / "formal/experimental/f0029/rust_search_stage.py"))
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            stage["source_profile"](work, stage["sources"](work, work))


if __name__ == "__main__":
    unittest.main()

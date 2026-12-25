"""The strict installation refuses sources whose recorded digests are stale.

Its workflow runs after a merge, and only when the push touches its inputs, so compare the
digests on every pull request. This stages the sources the way b3-install does, without Lean.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFESTS = ("sources.sha256", "anchor.sha256")


class SourcePins(unittest.TestCase):
    def test_manifest_rows(self) -> None:
        stale = []
        for manifest in MANIFESTS:
            for row in (ROOT / "ci/experimental/f0029" / manifest).read_text().splitlines():
                digest, name = row.split("  ")
                path = ROOT / name
                if not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
                    stale.append(f"{manifest}: {name}")
        self.assertEqual(stale, [], "these files changed; record their new digests")

    def test_reviewed_consumer_sources(self) -> None:
        # PIN and SOURCE_PIN in rust_search_stage.py each hash a whole staged tree.
        stage = runpy.run_path(str(ROOT / "formal/experimental/f0029/rust_search_stage.py"))
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            stage["source_profile"](work, stage["sources"](work, work))


if __name__ == "__main__":
    unittest.main()

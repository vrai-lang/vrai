"""Instantiate the #273 checker derivation on the pinned #581 fixture only."""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = "SourceSem.Fixtures.lostUpdate"
MODELS = ("one_proc", "two_procs")


def stage(out: Path) -> None:
    # The finite reader re-quotes the fixture independently. sameInput
    # checks equality with the actual Lean graph, including paths and spans.
    prefix = "def lostUpdate : Surface.Graph := source_graph% "
    source = (out / "SemFixtures.lean").read_text()
    (literal,) = [line.removeprefix(prefix) for line in source.splitlines() if line.startswith(prefix)]
    graph = json.loads(literal)
    for name in MODELS:
        dest = out / name
        dest.mkdir()
        (dest / "surface.json").write_text(graph)
        (dest / "selection").write_text(name)
        for leaf in ("RustSearchFront", "InstanceRustInit", "InstanceRustGraph"):
            text = (HERE / (leaf + ".lean")).read_text()
            if leaf == "RustSearchFront":
                # Keep the checker declarations through Residual.accepts.
                # finish requires an observed packet. This gate has none.
                text, _ = text.split("\nopen Pipeline.Surface\n\ntheorem finish ")
                text = text.replace(
                    "import RustSearchKernel", "import RustSearchQuote\nimport SemFixtures"
                )
                text += "\nend F0029.RustSearch.Kernel\n"
            if "capture.1.graph" not in text or "capture.1.id.model" not in text:
                raise ValueError(f"{leaf} no longer uses the expected checker inputs")
            text = text.replace("capture.1.graph", FIXTURE)
            text = text.replace("capture.1.id.model", json.dumps(name))
            (dest / (leaf + ".lean")).write_text(text)


if __name__ == "__main__":
    stage(Path(sys.argv[1]))

"""Export two distinguishable initializers, leaving both corpus inputs intact."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys


def controls(exporter: Path, out: Path) -> None:
    path = Path("examples/effects/init_order.spock")
    source = (Path(__file__).resolve().parents[3] / "spock" / path).read_text()
    if source.count("a.add(0)") != 1 or source.count("right: a2, left: b") != 1:
        raise ValueError("unexpected initializer")
    right = source.replace("a.add(0)", "a.add(1)")
    left = right.replace("right: a2, left: b", "right: b, left: a2")
    lines = ["import SemQuote", "namespace SourceSem.Chunks.Effects.Control"]
    for name, text in [("rightOne", right), ("leftOne", left)]:
        work = out / name
        (work / path.parent).mkdir(parents=True)
        (work / path).write_text(text)
        raw = subprocess.check_output([exporter, path], cwd=work)
        data = json.dumps(json.loads(raw), sort_keys=True, separators=(",", ":"))
        lines.append(f"def {name} : Surface.Graph := source_graph% {json.dumps(data)}")
    lines.extend(["end SourceSem.Chunks.Effects.Control", ""])
    (out / "ControlGraphs.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    controls(Path(sys.argv[1]), Path(sys.argv[2]))

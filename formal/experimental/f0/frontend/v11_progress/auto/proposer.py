"""Ask the automatic proposer of ../../v11_sym/auto for invariants.

It runs in a process of its own, because its modules have the names of those here. What it answers is a guess like any other: the
kernel checks the invariants with everything else.

    python3 -B proposer.py BUILD OUT LEAN DUMP NATIVE MODEL GRAPH NAME

is that process. It writes OUT/NAME/receipt.json, and OUT/NAME/proposal.json if there is a proposal.
"""
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

LANE = Path(__file__).resolve().parents[2] / "v11_sym/auto"
WALL = 1200  # seconds. It has limits of its own in CPU seconds


@dataclass(frozen=True)
class Answer:
    receipt: dict[str, Any]  # its `policy` is the digest of the proposer
    proposal: dict[str, Any] | None


@dataclass(frozen=True)
class Proposer:
    native: Path
    paths: dict[str, Path]

    @staticmethod
    def make(paths: dict[str, Path], native: Path) -> "Proposer":
        """Compile its programs into `native`."""
        subprocess.run([sys.executable, "-B", LANE / "native.py", paths["build"], native, paths["lean"]], check=True,
                       stdout=subprocess.DEVNULL)
        return Proposer(native, paths)

    def ask(self, graph: bytes, model: str, out: Path) -> Answer:
        out.mkdir()
        (out / "graph.json").write_bytes(graph)
        done = subprocess.run([sys.executable, "-B", __file__, self.paths["build"], out, self.paths["lean"], self.paths["dump"],
                               self.native, model, out / "graph.json", "answer"], capture_output=True, text=True, timeout=WALL)
        if done.returncode:
            raise RuntimeError(f"the proposer: {(done.stderr or done.stdout).strip()[-300:]}")
        found = out / "answer/proposal.json"
        return Answer(json.loads((out / "answer/receipt.json").read_text()), json.loads(found.read_text()) if found.exists() else None)


def main() -> None:
    build, out, lean, dump, native, model, graph, name = sys.argv[1:]
    sys.path[0] = str(LANE)
    import propose

    paths = propose.setting([build, out, lean, dump, native])
    receipt = propose.attempt(propose.Request(Path(graph).read_bytes(), model), paths, name, prove_it=False)
    (Path(out) / name / "receipt.json").write_text(json.dumps(receipt))


if __name__ == "__main__":
    main()

"""Ask the automatic proposer of v11_sym/auto for invariants, unchanged and from a checkout of the commit at which it was frozen.

It is on no branch that this directory is merged with yet, so a checkout is made. It runs in a process of its own, because its modules
have the names of those here. What it answers is a guess like any other: the kernel checks the invariants with everything else.

    python3 -B proposer.py CHECKOUT BUILD OUT LEAN DUMP NATIVE MODEL GRAPH NAME

is that process. It writes OUT/NAME/receipt.json, and OUT/NAME/proposal.json if there is a proposal.
"""
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
COMMIT = "cdcbc7d37ee54bf23605f32519c9f76ec134c956"  # codex/17b-auto-symbolic, #721
DIGEST = "f28a1b87135e5e89"  # of its policy
LANE = "formal/experimental/f0/frontend/v11_sym/auto"
MODULES = ("RankHint", "RankAudit", "RankingStatementV11")  # what its programs import and ../check.py does not
WALL = 1200  # seconds. It has limits of its own in CPU seconds


@dataclass(frozen=True)
class Answer:
    receipt: dict[str, Any]
    proposal: dict[str, Any] | None


@dataclass(frozen=True)
class Proposer:
    checkout: Path
    native: Path
    paths: dict[str, Path]

    @staticmethod
    def make(paths: dict[str, Path], place: Path) -> "Proposer":
        """Check the commit out below `place` and compile its programs there. `paths["build"]` has MODULES too."""
        checkout, native = place / "frozen", place / "native"
        git = ["git", "-C", str(ROOT)]
        subprocess.run([*git, "fetch", "-q", "--depth=1", "origin", COMMIT], check=True)
        subprocess.run([*git, "worktree", "add", "-q", "--detach", str(checkout), COMMIT], check=True)
        subprocess.run([sys.executable, "-B", checkout / LANE / "native.py", paths["build"], native, paths["lean"]], check=True,
                       stdout=subprocess.DEVNULL)
        return Proposer(checkout, native, paths)

    def ask(self, graph: bytes, model: str, out: Path) -> Answer:
        out.mkdir()
        (out / "graph.json").write_bytes(graph)
        done = subprocess.run([sys.executable, "-B", __file__, self.checkout, self.paths["build"], out, self.paths["lean"],
                               self.paths["dump"], self.native, model, out / "graph.json", "answer"],
                              capture_output=True, text=True, timeout=WALL)
        if done.returncode:
            raise RuntimeError(f"the proposer: {(done.stderr or done.stdout).strip()[-300:]}")
        found = out / "answer/proposal.json"
        return Answer(json.loads((out / "answer/receipt.json").read_text()), json.loads(found.read_text()) if found.exists() else None)


def main() -> None:
    checkout, build, out, lean, dump, native, model, graph, name = sys.argv[1:]
    head = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    changed = subprocess.run(["git", "-C", checkout, "status", "--porcelain"], capture_output=True, text=True, check=True).stdout
    sys.path[0] = str(Path(checkout) / LANE)
    import propose

    if head != COMMIT or changed or propose.DIGEST[:16] != DIGEST:
        raise SystemExit(f"not the frozen proposer: {head}, policy {propose.DIGEST[:16]}")
    paths = propose.setting([build, out, lean, dump, native])
    receipt = propose.attempt(propose.Request(Path(graph).read_bytes(), model), paths, name, prove_it=False)
    (Path(out) / name / "receipt.json").write_text(json.dumps(receipt))


if __name__ == "__main__":
    main()

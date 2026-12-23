"""Check that this lane left every pinned, frozen and foreign file as it was in the base commit."""
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
BASE = "8931142b3a64cd3d0e874f35813067667cdd6c1b"
FRONTEND = "formal/experimental/f0/frontend/"
OWNED = (f"{FRONTEND}v11/", f"{FRONTEND}statement_v11/")
# The first evaluator for constraints. v1.1 replaced it, so its files may only go away.
RETIRED = (f"{FRONTEND}constraints/", f"{FRONTEND}contract-design/SourceConstraints.lean")
SIGNED = "formal/experimental/b0dep/b0-v1-source/"
FROZEN = ["formal/experimental/semantics/SemFrame.lean", "formal/experimental/semantics/SemEval.lean"]


def digest(path: str) -> str:
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT)


def main() -> None:
    pins = json.loads((ROOT / "formal/experimental/f0/frontend/review/pins.json").read_text())
    if len(pins["inputs"]) != 33 or len(pins["frozen"]) != 2:
        raise SystemExit("unexpected pin set")
    signed = {SIGNED + name: want for name, want in pins["frozen"].items()}
    for path, want in {**pins["inputs"], **signed}.items():
        if digest(path) != want:
            raise SystemExit(f"pinned file changed: {path}")
    for path in FROZEN:
        if (ROOT / path).read_bytes() != git("show", f"{BASE}:{path}"):
            raise SystemExit(f"frozen file changed: {path}")
    changed = git("diff", "--no-ext-diff", "--name-only", "--no-renames", BASE).decode().splitlines()
    changed += git("ls-files", "--others", "--exclude-standard").decode().splitlines()
    gone = {p for p in changed if p.startswith(RETIRED) and not (ROOT / p).exists()}
    outside = [p for p in changed if not p.startswith(OWNED) and p not in gone]
    if outside:
        raise SystemExit(f"changes outside this lane: {outside}")
    print(f"33 pinned inputs, 2 signed inventories, {len(FROZEN)} frozen files unchanged; "
          f"{len(set(changed) - gone)} changed files, all in v11/ or statement_v11/, and {len(gone)} retired")


if __name__ == "__main__":
    main()

"""Check that v1.1 left every pinned and frozen file as it was in v1.0.1, the base commit."""
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
BASE = "43f931c65fbede2312d40fae8a33f12aa9f610f3"
V11 = "formal/experimental/f0/frontend/v11/"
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
    changed = git("diff", "--no-ext-diff", "--name-only", BASE).decode().splitlines()
    changed += git("ls-files", "--others", "--exclude-standard").decode().splitlines()
    outside = [p for p in changed if not p.startswith(V11)]
    if outside:
        raise SystemExit(f"changes outside v11: {outside}")
    print(f"33 pinned inputs, 2 signed inventories, {len(FROZEN)} frozen files unchanged; "
          f"{len(set(changed))} changed files, all under v11/")


if __name__ == "__main__":
    main()

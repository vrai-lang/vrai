"""Two separate checks. The first holds on any tree, the second is about one lane.

    python3 -B pins.py                      signed and frozen files have their recorded digests
    python3 -B pins.py BASE PATH [PATH ...]  since commit BASE, only files under these paths differ

A merged tree changes the files of several lanes, so it must pass the first check and has no single
owner to name in the second.
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
PINS = "formal/experimental/f0/frontend/review/pins.json"
SIGNED = "formal/experimental/b0dep/b0-v1-source/"
FROZEN = ("formal/experimental/semantics/SemFrame.lean", "formal/experimental/semantics/SemEval.lean")


def protected(root: Path) -> dict[str, str]:
    """Every protected file and its recorded digest. The frozen files are among the inputs."""
    pins = json.loads((root / PINS).read_text())
    if len(pins["inputs"]) != 33 or len(pins["frozen"]) != 2 or not set(FROZEN) <= pins["inputs"].keys():
        raise SystemExit("unexpected pin set")
    return pins["inputs"] | {SIGNED + name: want for name, want in pins["frozen"].items()}


def digests(root: Path = ROOT) -> None:
    changed = [path for path, want in protected(root).items() if (root / path).is_symlink()
               or not (root / path).is_file()
               or hashlib.sha256((root / path).read_bytes()).hexdigest() != want]
    if changed:
        raise SystemExit(f"protected files changed: {changed}")
    print("33/33 pinned inputs, SemFrame.lean and SemEval.lean among them, and 2/2 signed inventories unchanged")


def owned(base: str, paths: list[str]) -> None:
    def git(*args: str) -> list[str]:
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, text=True).splitlines()

    changed = set(git("diff", "--no-ext-diff", "--name-only", "--no-renames", base, "--")
                  + git("ls-files", "--others", "--exclude-standard"))
    outside = sorted(p for p in changed if not any(p == own or p.startswith(own.rstrip("/") + "/") for own in paths))
    if outside:
        raise SystemExit(f"changes outside {paths}: {outside}")
    print(f"{len(changed)} files differ from {base}, all under {paths}")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        raise SystemExit("name the paths that may differ")
    if sys.argv[1:]:
        owned(sys.argv[1], sys.argv[2:])
    else:
        digests()

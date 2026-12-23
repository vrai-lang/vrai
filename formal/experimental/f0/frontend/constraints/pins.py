"""Fail unless every pinned v1.0.1 input is byte-identical and no other path changed.

usage: pins.py BASE_COMMIT
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
FRONTEND = "formal/experimental/f0/frontend/"
INVENTORIES = "formal/experimental/b0dep/b0-v1-source/"
OWNED = (FRONTEND + "constraints/", FRONTEND + "contract-design/SourceConstraints.lean")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).splitlines()


def main():
    pins = json.loads((HERE.parent / "review/pins.json").read_text())
    bad = []
    frozen = {INVENTORIES + name: digest for name, digest in pins["frozen"].items()}
    for path, digest in {**pins["inputs"], **frozen}.items():
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            bad.append(f"changed pin {path}")
    changed = set(git("diff", "--name-only", sys.argv[1]))
    changed |= set(git("ls-files", "--others", "--exclude-standard"))
    bad += [f"outside scope {p}" for p in sorted(changed) if not p.startswith(OWNED)]
    print("\n".join(bad) or f"{len(pins['inputs'])} inputs and {len(pins['frozen'])} inventories "
          f"unchanged, {len(changed)} changed paths all in scope")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

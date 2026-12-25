"""Compile the B1 action rules against the pinned scalar library, and audit their axioms."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "b1provider"))
import build  # noqa: E402

P2 = ("ScalarExtension", "ScalarPair", "ScalarCompile")
MODULES = ("ActionRules", "RecordRule", "ActionReader")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'(\S+)' depends on axioms: \[([^\]]*)\]")


def audit(name: str, output: str) -> int:
    """Every audited theorem uses only Lean's three standard axioms."""
    found = AUDIT.findall(output)
    if not found:
        raise ValueError(f"{name}: no axiom audit")
    for theorem, axioms in found:
        extra = {a.strip() for a in axioms.split(",")} - AXIOMS
        if extra:
            raise ValueError(f"{theorem}: unexpected axioms {sorted(extra)}")
    return len(found)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="output of b1provider/build.py")
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    library, lean = args.library.absolute(), args.lean.absolute()
    build.pinned(lean, build.COMPILER)
    pins = {m.stem + ".olean": m.object for m in build.inventory()}
    build.check_tree(library, pins)
    with TemporaryDirectory(prefix="b1rules-") as scratch:
        work = Path(scratch)
        for name in P2 + MODULES:
            source = (HERE.parent / "p2" if name in P2 else HERE) / f"{name}.lean"
            (work / source.name).write_bytes(source.read_bytes())
            run = subprocess.run(
                [
                    lean,
                    "-j1",
                    "-M4096",
                    "-s65536",
                    "-DwarningAsError=true",
                    "-o",
                    f"{name}.olean",
                    source.name,
                ],
                cwd=work,
                env={**os.environ, "LEAN_PATH": f"{work}:{library}"},
                capture_output=True,
                text=True,
            )
            if run.returncode:
                sys.exit(f"{name} failed\n{run.stdout}{run.stderr}")
            audited = audit(name, run.stdout) if name in MODULES else 0
            print(f"checked {name}, {audited} audited", flush=True)
    build.check_tree(library, pins)


if __name__ == "__main__":
    main()

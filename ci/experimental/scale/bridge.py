"""Hosted proof-only preflight, using the pinned consumer's import closure."""
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[3]
out = Path(sys.argv[1])
out.mkdir(mode=0o700)
stage = runpy.run_path(str(root / "formal/experimental/f0029/rust_search_stage.py"))
edges = stage["sources"](out, out)
needed: set[str] = set()


def visit(name: str) -> None:
    if name not in needed:
        needed.add(name)
        for parent in edges[name]:
            visit(parent)


visit("Certificate273.IRClosure")
lean = stage["toolchain"]()
stage["compile_base"](out, lean, {k: v for k, v in edges.items() if k in needed})
for name in ("Indexed", "IndexedControls"):
    subprocess.run([lean, "-j1", "-M7168", "-DwarningAsError=true", "-o",
                    out / "modules" / (name + ".olean"), name + ".lean"],
                   cwd=root / "formal/experimental/scale",
                   env={"LEAN_PATH": str(out / "modules")}, check=True)

"""Hosted proof-only preflight, using the pinned consumer's import closure."""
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


lean = stage["toolchain"]()


def compile_probe(name: str, output: Path) -> None:
    subprocess.run([lean, "-j1", "-M7168", "-DwarningAsError=true", "-o",
                    output / (name + ".olean"), name + ".lean"],
                   cwd=root / "formal/experimental" / ("f0029" if name == "RustSearchChunks" else "scale"),
                   env={"LEAN_PATH": f"{out}:{out / 'modules'}"}, check=True)

targets = {
    "closure": ("CertifiedRun.Cover", ["Indexed", "IndexedControls", "Chunks"]),
    "decoder": ("RustSearchPacket", ["ExactDecode"]),
    "rows": ("RustSearch", ["RustSearchChunks", "Indexed", "Chunks", "BoundRows", "SourceIndex"]),
}
module, probes = targets[sys.argv[2]]
if module == "RustSearchPacket":
    compile_probe("Unique", out)
visit(module)
stage["compile_base"](out, lean, {k: v for k, v in edges.items() if k in needed})
for name in probes:
    compile_probe(name, out / "modules")

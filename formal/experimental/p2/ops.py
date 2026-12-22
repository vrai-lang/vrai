"""Private P2 source preflight and guarded Lean packet. No installation."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "b1provider"))
import build  # noqa: E402

SPEC = ROOT / "spock/specs/two_phase_handshake.spock"
SOURCE = "d5bc8e8bb4c208e727e7c842fc221a67c79dbc59e85bf112aa00014d87770fce"
GRAPH = "33ed9eb9017abe2867c527299e7d7fa956c4ae7f92b8104aa1c5bf367c981f24"
MODULES = ("ScalarExtension", "ScalarPair", "ScalarCompile", "ScalarControls", "Terminal", "TerminalControls")


def preflight(exporter: Path) -> bytes:
    build.pinned(SPEC, SOURCE)
    graph = subprocess.check_output([exporter.resolve(strict=True), "--inventory", SPEC.name],
                                    cwd=SPEC.parent)
    build.checked(graph, GRAPH, "unchanged inventory graph")
    build.pinned(SPEC, SOURCE)
    available = {m.module for m in build.inventory()}
    for name in MODULES:
        code = (HERE / f"{name}.lean").read_text()
        for line in code.splitlines():
            if line.startswith("import ") and line[7:] not in available:
                raise ValueError(f"{name}: unresolved import {line}")
        available.add(name)
    print(f"P2 source {SOURCE}, graph {GRAPH}, {len(MODULES)} modules", flush=True)
    return graph


def verify(graph: bytes, library: Path, lane: Path, lean: Path) -> None:
    build.check_tools(lane, lean)
    pins = {m.stem + ".olean": m.object for m in build.inventory()}
    build.check_tree(library, pins)
    loader = build.pinned(build.LOADER, build.BOOTSTRAP).decode()
    with TemporaryDirectory(prefix="p2-") as scratch:
        work = Path(scratch)
        (work / "graph.json").write_bytes(graph)
        for name in MODULES:
            source = f"{name}.lean"
            (work / source).write_bytes((HERE / source).read_bytes())
            build.check_tools(lane, lean)
            subprocess.run([Path(sys.executable).resolve(), "-IBS", "-c", loader,
                            lane, build.LANE, build.GUARD, "--lean-path", f"{work}:{library}",
                            lean, "-j1", "-M16384", "-s65536", "-DwarningAsError=true",
                            "-o", f"{name}.olean", source], cwd=work, check=True)
            print(f"checked {name}", flush=True)
    build.check_tree(library, pins)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exporter", type=Path)
    parser.add_argument("--verify", nargs=3, type=Path, metavar=("LIB", "LANE", "LEAN"))
    args = parser.parse_args()
    data = preflight(args.exporter)
    if args.verify:
        verify(data, *(p.absolute() for p in args.verify))

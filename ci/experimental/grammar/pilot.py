"""Experimental #576 exporter comparison and installed admission controls."""
from graphlib import TopologicalSorter
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from install import build
from survey import capture, inventory

ROOT = Path(__file__).resolve().parents[3]
REVISION = "ff633e585551d44c7a63c89324dbe6c66077123c"
FRONT = Path("formal/experimental/f0029")


def clean(source: Path) -> None:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=source, text=True).strip()

    if (Path(git("rev-parse", "--show-toplevel")) != source or git("rev-parse", "HEAD") != REVISION
            or git("status", "--porcelain", "--ignored", "--untracked-files=all")):
        raise ValueError("expected pristine #576 admission checkout")
    pin = Path("formal/Pipeline/lean-toolchain")
    if (source / pin).read_bytes() != (ROOT / pin).read_bytes():
        raise ValueError("Lean toolchain mismatch")


def stage(front: Path, out: Path) -> list[str]:
    audit = runpy.run_path(str(front / "rust_imports.py"))
    parser = runpy.run_path(str(ROOT / "formal/experimental/semantics/firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    edges: dict[str, list[str]] = {}

    def visit(name: str) -> None:
        if name in edges:
            return
        src = audit["source"](name, front)
        if src.resolve() != src or not src.is_relative_to(front.parents[1]):
            raise ValueError(f"indirect source for {name}")
        edges[name] = sorted(audit["project"](parser["imports"](src.read_text())))
        dest = out / ("controls" if name == "DriverProbe" else "src")
        path = dest / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, path)
        for dep in edges[name]:
            visit(dep)

    visit("DriverProbe")
    order = list(TopologicalSorter(edges).static_order())
    if len(order) != 137 or order.pop() != "DriverProbe":
        raise ValueError("unexpected admission closure")
    shutil.copyfile(front / "installed/AdmissionCases.lean", out / "controls/AdmissionCases.lean")
    return order


def compare(table: Path, inputs: Path, dump: Path, out: Path) -> None:
    serial = out / "serial"
    parallel = out / "parallel"
    baseline = capture(table, inputs, dump, serial, 1)
    candidate = capture(table, inputs, dump, parallel, 2)
    if list(baseline) != list(candidate):
        raise ValueError("different assignments")
    for name in baseline:
        graph = Path(name) / "surface.json"
        if (serial / graph).read_bytes() != (parallel / graph).read_bytes():
            raise ValueError(f"different parallel graph for {name}")
        source = parallel / name / "source"
        source.mkdir()
        (source.parent / (name + ".spock")).rename(source / (name + ".spock"))
    print("108 parallel graphs match serial exports", flush=True)


def admission(front: Path, out: Path, action: str, *args: str) -> None:
    subprocess.run([sys.executable, "-B", "-OO", "-m", "installed.admission", action,
                    out / "controls", *args], cwd=front, check=True, timeout=180)


def pilot(source: Path, inputs: Path, out: Path, supplied: Path | None) -> None:
    clean(source)
    front = source / FRONT
    table = front / "challenge/GrammarResults.tsv"
    inventory(table, inputs)
    order = stage(front, out)
    exporter = supplied or build(source, out, "spock_types", "--example", "surface_ast_dump")
    dump = out / "proof-only/surface_ast_dump"
    dump.parent.mkdir()
    shutil.copy2(exporter, dump)
    compare(table, inputs, dump, out)
    admission(front, out, "prepare", str(out), str(out / "parallel"))
    work = out / "controls"
    graphs = json.loads((work / "cases.json").read_bytes())
    if len(graphs) != 38:
        raise ValueError("incomplete admission controls")
    for name in graphs.keys() - {"bounded-global", "initial-false-global"}:
        if graphs[name] != json.loads((out / "parallel" / name / "surface.json").read_bytes()):
            raise ValueError(f"control graph mismatch for {name}")
    clean(source)
    print(f"Staged {len(order)} imports, 2 Lean leaves and 38 control graphs", flush=True)
    if supplied is not None:
        return
    compile_one = runpy.run_path(str(ROOT / "ci/experimental/f0029/gate.py"))["compile_one"]
    modules = out / "modules"
    for name in order:
        compile_one(out / "src", name, [modules])
    for name in ("DriverProbe", "AdmissionCases"):
        compile_one(work, name, [work, modules])
    admission(front, out, "check")
    clean(source)


if __name__ == "__main__":
    mode, checkout, probes, *binary = sys.argv[1:]
    source = Path(checkout).resolve()
    inputs = Path(probes).resolve()
    if mode == "inventory" and not binary:
        clean(source)
        rows = inventory(source / FRONT / "challenge/GrammarResults.tsv", inputs)
        print(f"{len(rows)} verified probes")
        sys.exit(0)
    if not ((mode == "stage" and len(binary) == 1) or (mode == "linux" and not binary)):
        sys.exit("expected stage SOURCE INPUTS BINARY or linux SOURCE INPUTS")
    with TemporaryDirectory() as temp:
        pilot(source, inputs, Path(temp).resolve(),
              Path(binary[0]) if binary else None)

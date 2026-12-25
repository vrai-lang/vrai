"""Stage an experimental fixed-size use of the #576 family proof. Never issue a receipt."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GATE = runpy.run_path(str(HERE / "gate.py"))
FRONT = GATE["FRONT"]
require = GATE["require"]
ALIASES = {
    "FamilyTail": "FamilyCommitStep", "FamilyInstance": "FamilyCommitGoal",
    "FamilyChecks": "FamilyAbsent", "FamilyGoals": "FamilyOneGoal",
}
ROOTS = {"RustFamilyEstablished"}
CONTROL = "RustFamilyAudit"
PACKET = {"RustSearchKernel", "RustSearchFront", "RustSearchInventory"}


def proof_plan(out: Path, base: set[str], audit: dict, parser: dict
               ) -> tuple[dict[str, Path], dict[str, set[str]]]:
    """One reviewed dependency closure for the retained check and installed verifier."""
    extra = GATE["pinned"]("anchor.sha256")
    require(not extra & GATE["pinned"](), "family and foundation inventories overlap")
    require(all(p.parent == FRONT and p.suffix == ".lean" for p in extra), "invalid family path")

    control = FRONT / (CONTROL + ".lean")
    require(control in extra, "missing test leaf")
    extra.remove(control)
    aliases = {v: k for k, v in ALIASES.items()}
    paths = {aliases.get(p.stem, p.stem): p for p in extra}
    require(len(paths) == len(extra) and not paths.keys() & (base | PACKET),
            "ambiguous family module")
    for name in sorted(PACKET):
        paths[name] = FRONT / (name + ".lean")
    edges: dict[str, set[str]] = {}
    for name in sorted(paths.keys() | base):
        source = paths.get(name, out / "src" / (name.replace(".", "/") + ".lean"))
        edges[name] = audit["project"](parser["imports"](source.read_text()))
    order = list(TopologicalSorter({k: sorted(v) for k, v in edges.items()}).static_order())
    require(set(order) == edges.keys(), f"unknown dependencies: {set(order) - edges.keys()}")
    reached: set[str] = set()
    pending = list(ROOTS)
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(edges[name])
    audit["check"](ROOTS, edges, (base & reached) | paths.keys())
    require(audit["project"](parser["imports"](control.read_text())) == ROOTS,
            "unexpected audit imports")
    return paths, {name: edges[name] for name in order if name in reached}


def stage(packet: Path, expected: str, out: Path) -> dict[str, set[str]]:
    raw = packet.read_bytes()
    require(sha256(raw).hexdigest() == expected, "unexpected packet digest")
    data = json.loads(raw)
    require(data["requested"]["model"] == "three_rms", "wrong anchor selection")
    out.mkdir()
    shared, _ = GATE["stage"](out)
    audit = runpy.run_path(str(FRONT / "rust_imports.py"))
    parser = runpy.run_path(str(out / "generic/firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    paths, reached = proof_plan(out, set(shared) - audit["CONTROL_ONLY"], audit, parser)

    dest = out / "anchor"
    dest.mkdir()
    (dest / "rust-run.json").write_bytes(raw)
    (dest / "selection").write_text(data["requested"]["model"])
    (dest / "surface.json").write_text(
        json.dumps(data["graph"], ensure_ascii=False, separators=(",", ":")))
    for name, source in paths.items():
        shutil.copyfile(source, dest / (name + ".lean"))
    control = FRONT / (CONTROL + ".lean")
    shutil.copyfile(control, dest / control.name)
    local = [name for name in reached if name in paths]
    for stem, names in (("shared", [n for n in shared if n in reached]), ("anchor", local)):
        (out / (stem + ".list")).write_text("".join(n.replace(".", "/") + "\n" for n in names))
    print(f"family firewall: {len(reached)} project modules, {len(local)} packet modules")
    return reached


def compiled(packet: Path, expected: str, report: Path) -> None:
    audit = runpy.run_path(str(FRONT / "rust_imports.py"))
    with TemporaryDirectory() as tmp:
        graph = stage(packet, expected, Path(tmp) / "fresh")
    actual = audit["compiled_edges"](report, graph)
    audit["check"](ROOTS, actual, set(graph))
    print(f"compiled family firewall: {len(actual)} project modules without audit or probes")


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--audit":
        compiled(Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
    elif len(sys.argv) == 4:
        stage(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
    else:
        sys.exit("expected packet sha out or --audit packet sha report")

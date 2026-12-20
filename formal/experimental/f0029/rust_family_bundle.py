"""Build graph-dependent production lemmas inside the sealed #553 installation."""
from __future__ import annotations

from collections.abc import Callable
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = "FamilyAcceptedFull"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def closure(edges: dict[str, set[str]]) -> dict[str, set[str]]:
    """The exact project imports of the recording and translation endpoint."""
    found: dict[str, set[str]] = {}
    pending = [ROOT]
    while pending:
        name = pending.pop()
        if name in found:
            continue
        require(name in edges and name != "RustSearchKernel",
                f"unknown or packet-dependent bundle import: {name}")
        found[name] = edges[name]
        pending.extend(edges[name])
    require(len(found) == 280, "unexpected family bundle closure")
    return found


def export(exporter: Path, source: Path, model: str) -> bytes:
    # VRAI_CAPTURE selects the same relative source root as the fresh
    # capture. This exporter invocation observes no search or engine result.
    result = subprocess.run([exporter, "--inventory", source.name], cwd=source.parent,
                            env={"VRAI_CAPTURE": "family-build"}, capture_output=True,
                            check=True, timeout=60)
    graph = json.loads(result.stdout)
    require(graph.get("entry") == source.name and graph.get("root") == "." and
            graph["models"].count(model) == 1 and graph["lowered"][model] is None,
            "invalid exported family selection")
    return json.dumps(graph, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def prepare(checker: Path, work: Path, graph: bytes, model: str) -> list[str]:
    family = checker / "front/family"
    names = json.loads((family / "plan.json").read_bytes())["bundle"]
    (work / "surface.json").write_bytes(graph)
    (work / "selection").write_text(model, encoding="utf-8")
    for name in names:
        leaf = name + ".lean"
        shutil.copyfile(family / leaf, work / leaf)
    shutil.copyfile(checker / "RustFamilyBundleAudit.lean", work / "RustFamilyBundleAudit.lean")
    return names


def build(checker: Path, exporter: Path, source: Path, model: str,
          audit: Callable[[Path, dict[str, set[str]]], dict[str, set[str]]]) -> None:
    start = monotonic()
    check = runpy.run_path(str(checker / "rust_search_check.py"))["check"]
    identity = sha256(exporter.read_bytes()).hexdigest()
    graph = export(exporter, source, model)
    with TemporaryDirectory(dir=checker.parent) as tmp:
        work = Path(tmp)
        names = prepare(checker, work, graph, model)
        for name in [*names, "RustFamilyBundleAudit"]:
            check(work, name)
        require((work / "surface.json").read_bytes() == graph and
                (work / "selection").read_bytes() == model.encode(), "changed family input")
        plan = json.loads((checker / "front/family/plan.json").read_bytes())
        edges = {**json.loads((checker / "edges.json").read_bytes()),
                 **plan["shared"], **plan["local"]}
        expected = closure({k: set(v) for k, v in edges.items()})
        imports = audit(work / "bundle-imports.json", expected)
        bundle = checker / "bundle"
        objects = bundle / "modules"
        objects.mkdir(parents=True)
        (bundle / "surface.json").write_bytes(graph)
        (bundle / "selection").write_bytes(model.encode())
        (bundle / "imports.json").write_text(json.dumps(
            {k: sorted(v) for k, v in imports.items()}, sort_keys=True))
        require(sha256(exporter.read_bytes()).hexdigest() == identity, "changed family exporter")
        (bundle / "exporter.sha256").write_text(identity + "\n")
        for name in names:
            leaf = name + ".olean"
            shutil.copyfile(work / leaf, objects / leaf)
    size = sum(p.stat().st_size for p in bundle.rglob("*") if p.is_file())
    print(f"family bundle: {model}, {len(names)} objects, {len(imports)} project modules, "
          f"{size} bytes, {monotonic() - start:.3f}s", file=sys.stderr)

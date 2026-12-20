"""Close the #585 firewall over project sources and loaded Lean modules."""

from __future__ import annotations

import json
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
# Entry points are outside the generic closure. Only the control runner
# and the import audit may import the probes.
PROBES = "RustSearchProbes"
CONTROL_ONLY = {PROBES, "SemCorrupt"}
ENTRY = {"RustSearchVerify": {"InstanceRustInventory"}, "RustSearchControls": {PROBES},
         "RustSearchProofAudit": {"RustSearchVerify"},
         "RustSearchKernel": {"RustSearchQuote", "RustSearchChunks"},
         "RustSearchChunks": {"RustSearch"},
         "RustSearchFront": {"RustSearchKernel"},
         "RustSearchPlain": {"RustSearchFront"},
         "RustSearchActions": {"RustSearchPlain"},
         "RustSearchDispatch": {"RustSearchActions", "FamilyInvoke"},
         "RustSearchPredicates": {"RustSearchDispatch"},
         "InstanceRustBodies": {"RustSearchPredicates", "InstanceRustInit", "InstanceMembers"},
         "InstanceRustSettings": {"InstanceRustBodies"},
         "InstanceRustGraph": {"InstanceRustSettings"},
         "InstanceRustReaders": {"InstanceRustGraph", "InstanceDerivation", "RustSearchInventory"},
         "RustSearchInventory": {"RustSearchKernel", "FamilyBehavior"},
         "InstanceRustInputs": {"InstanceRustReaders"},
         "InstanceRustParts": {"InstanceRustInputs"},
         "InstanceRustProduction": {"InstanceRustParts"},
         "InstanceRustInventory": {"InstanceRustProduction"},
         "InstanceRustInit": {"RustSearchPlain", "InstanceRecord"},
         "InstanceRustSwap": {"RustSearchKernel", "InstanceInput"},
         "RustSearchImportAudit": {"RustSearchQuote", PROBES}}
LIBRARY = {"Init", "Lean", "Std"}


def source(module: str, generic: Path) -> Path:
    package = module.split(".")[0]
    path = module.replace(".", "/") + ".lean"
    if package.startswith(("Sem", "Scope")):
        return generic / path
    if package == "CertifiedRun":
        return FORMAL / "experimental/certified" / path
    if package == "Certificate273":
        return FORMAL / path
    if "." not in module and module != "TypedTLA":
        return HERE / path
    return FORMAL / package / path


def project(names: list[str]) -> set[str]:
    return {name for name in names if name.split(".")[0] not in LIBRARY}


def check(roots: set[str], edges: dict[str, set[str]], allowed: set[str]) -> None:
    pending = [(root,) for root in roots]
    seen: set[str] = set()
    while pending:
        path = pending.pop()
        name = path[-1]
        if name in seen:
            continue
        if name not in allowed or name not in edges:
            raise ValueError("unapproved or missing module: " + " -> ".join(path))
        seen.add(name)
        pending.extend((*path, child) for child in sorted(edges[name]))
    if seen != allowed:
        raise ValueError(f"unused import permissions: {sorted(allowed - seen)}")


def compiled_edges(path: Path, expected: dict[str, set[str]]) -> dict[str, set[str]]:
    loaded: dict[str, set[str]] = {}
    for name, deps in json.loads(path.read_text()):
        if name.split(".")[0] in LIBRARY:
            continue
        if name in loaded:
            raise ValueError(f"duplicate compiled module: {name}")
        loaded[name] = project(deps)
    for name in sorted(loaded.keys() | expected.keys()):
        if loaded.get(name) != expected.get(name):
            raise ValueError(f"compiled imports differ for {name}: {loaded.get(name)} vs {expected.get(name)}")
    return loaded


def main(generic: Path, compiled: Path | None = None, numeric: Path | None = None,
         proof: Path | None = None) -> None:
    # Use the same tokenizer as the pinned #581 firewall, including
    # nested comments, quoted names and public/meta imports.
    parser = runpy.run_path(str(generic / "firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    imports = parser["imports"]
    allowed = set((HERE / "rust-search.modules").read_text().split())
    for entry, required in ENTRY.items():
        if project(imports(source(entry, generic).read_text())) != required:
            raise ValueError(f"unexpected entry imports: {entry}")
    with_controls = allowed | CONTROL_ONLY
    sources = {name: project(imports(source(name, generic).read_text()))
               for name in with_controls}
    check({"RustSearchQuote"}, sources, allowed)
    check({"RustSearchQuote", PROBES}, sources, with_controls)
    # Regression for the former transitive WitnessInput dependency.
    # Plant an import in memory, leaving the shared parent's file intact.
    parent, fixture = "CertifiedRun.Request", "Pipeline.Surface.GenG.LostUpdate"
    planted = f"public meta import {fixture}\n" + source(parent, generic).read_text()
    try:
        check({"RustSearchQuote"}, {**sources, parent: project(imports(planted))}, allowed)
    except ValueError as error:
        if not str(error).endswith(f"{parent} -> {fixture}"):
            raise
    else:
        raise ValueError(f"accepted planted fixture in {parent}")
    print(f"source firewall: {len(allowed)} generic project modules")
    if compiled is None:
        return
    # The gate loads the generic consumer and the probes without running
    # a capture. A stale shared parent must not supply a different graph.
    loaded = compiled_edges(compiled, sources)
    check({"RustSearchQuote"}, loaded, allowed)
    check({"RustSearchQuote", PROBES}, loaded, with_controls)
    print(f"compiled firewall: {len(loaded)} project modules including the probes")
    if numeric is None and proof is None:
        return
    if numeric is None or proof is None:
        raise ValueError("supply both the numeric sources and the compiled proof graph")
    # The final theorem imports the per-packet derivation. Audit its full
    # closure independently, excluding both the probes and the audit leaf.
    extra = set((HERE / "rust-proof.modules").read_text().split())
    if extra & with_controls:
        raise ValueError("proof inventory overlaps the generic or control modules")
    expected = {name: sources[name] for name in allowed}
    for name in extra:
        if name.startswith("Family"):
            path = numeric / (name + ".lean")
        else:
            path = source("InstanceProgram" if name == "InstanceDerivation" else name, generic)
        expected[name] = project(imports(path.read_text()))
    check({"RustSearchVerify"}, expected, allowed | extra)
    actual = compiled_edges(proof, expected)
    check({"RustSearchVerify"}, actual, allowed | extra)
    print(f"proof firewall: {len(actual)} project modules without probes")


if __name__ == "__main__":
    try:
        main(*map(Path, sys.argv[1:]))
    except ValueError as error:
        sys.exit(f"Rust search firewall: {error}")

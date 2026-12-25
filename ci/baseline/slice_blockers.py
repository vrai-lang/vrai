"""What keeps a model out of the strict path's invariant-only slice, read from the lowered model.

    slice_blockers.py facts INVENTORY INSTALL OUT        the lowered model fields the slice test reads, per identity
    slice_blockers.py report FACTS STRICT_ROWS JSON MD   capabilities, overlap and the cheapest additions

The CLI refuses every model outside the slice with one message ("outside the explicit invariant
capture slice"). The slice test is a conjunction over fields of the lowered model (`Inputs::load` in
certified_strict/search/input.rs): `expect` is the default, invariants are non-empty, `deadlock` is false,
and assumptions, constraints, step constraints, inductive invariants, step properties, properties,
fairness, refinements, rankings, closure, covers, symmetry, a view and a terminal are all empty or absent.
`facts` reads those fields from the CLI's own `--ir-json` lowering, so no capability is guessed.
`report` names every field that is out of bounds as a capability, and checks the reading against the
strict run: every identity the CLI refused must have at least one blocker, and every identity that got
past the slice must have none. A disagreement fails the report.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

from inventory import SCRATCH, InventoryError, load, require, sha256, write
from run import extract

SLICE_MESSAGE = "outside the explicit invariant capture slice"
# Temporal formulas, by what they use. The strongest operator names the property.
TEMPORAL = ("probability", "branching", "past", "leads_to", "eventually", "step_formula", "always", "state")
LISTED = ("assumptions", "constraints", "step_constraints", "inductive", "step_properties", "fairness",
          "refinements", "rankings", "closure", "covers", "symmetry")


def operators(formula: Any, found: set[str]) -> None:
    """The Temporal variants in a serialized formula, by shape: expressions inside it are not walked."""
    require(isinstance(formula, dict) and len(formula) == 1, "unexpected temporal formula shape")
    (tag, body), = formula.items()
    if tag == "State":
        found.add("state")
    elif tag == "Step":
        found.add("step_formula")
    elif tag in ("Not", "Always", "Eventually"):
        found.add({"Always": "always", "Eventually": "eventually"}.get(tag, "state"))
        operators(body, found)
    elif tag in ("And", "Or"):
        for item in body:
            operators(item, found)
    elif tag in ("Implies", "LeadsTo"):
        if tag == "LeadsTo":
            found.add("leads_to")
        for item in body:
            operators(item, found)
    elif tag in ("All", "Any"):
        operators(body[2], found)
    elif tag == "Branch":
        found.add("branching")
    elif tag == "Past":
        found.add("past")
    elif tag == "Probability":
        found.add("probability")
    else:
        raise InventoryError(f"unknown temporal variant {tag}")


def property_class(formula: Any) -> str:
    found: set[str] = set()
    operators(formula, found)
    return next(c for c in TEMPORAL if c in found)


def expect_label(graph: dict[str, Any], origin: str) -> str:
    """The `expect` setting of the model that set it: what it expects (`ok` included)."""
    for file in graph["files"]:
        for item in file["ast"]["items"]:
            model = item.get("Model")
            if model and model["name"]["text"] == origin:
                for entry in model["entries"]:
                    setting = entry.get("Set")
                    if setting and setting["key"]["text"] == "expect":
                        kind = setting["value"]["kind"]
                        if "Path" in kind:
                            return ".".join(s["text"] for s in kind["Path"]["segments"])
                        if "Call" in kind:
                            callee = kind["Call"]["callee"]["kind"]["Path"]["segments"]
                            return callee[-1]["text"] + "(..)"
                        return next(iter(kind))
    raise InventoryError(f"no expect setting on {origin}")


def model_facts(ir: dict[str, Any]) -> dict[str, Any]:
    """The fields of the lowered model the slice test reads. Absent keys are empty."""
    model = ir["model"]
    properties = model.get("properties", [])
    own = [p for p in properties if not p["name"].startswith("refines ")]
    facts: dict[str, Any] = {
        "invariants": len(model.get("invariants", [])), "deadlock": bool(model.get("deadlock")),
        "assumptions_only": bool(model.get("assumptions_only")), "view": model.get("view") is not None,
        "terminal": model.get("terminal") is not None,
        "properties": sorted(property_class(p["formula"]) for p in own),
        "refinement_properties": len(properties) - len(own)}
    for key in LISTED:
        facts[key] = len(model.get(key) or [])
    return facts


def attempts(inventory_path: Path, install: Path, out: Path) -> None:
    inv = load(inventory_path)
    require(not out.exists(), f"{out} exists")
    spock, exporter = install / "spock", install / "surface_ast_dump"
    with tempfile.TemporaryDirectory(dir=SCRATCH, prefix="slice.") as tmp:
        root = extract(inv, Path(tmp) / "src")
        graphs = {}
        wanted = sorted({i.entry for i in inv.identities if any(s.name == "expect" for s in i.settings)})
        if wanted:
            lines = subprocess.run([str(exporter), *wanted], cwd=root, capture_output=True, check=True).stdout.splitlines()
            graphs = {json.loads(line)["entry"]: json.loads(line) for line in lines}
        rows = []
        for identity in inv.identities:
            target = Path(tmp) / "ir.json"
            target.unlink(missing_ok=True)
            subprocess.run([str(spock), "check", identity.entry, "--model", identity.model, "--ir-json", str(target)],
                           cwd=root, capture_output=True, check=False, timeout=600)
            row: dict[str, Any] = {"identity": identity.key, "entry": identity.entry, "model": identity.model,
                                   "requests": len(identity.requests), "loaded": target.exists()}
            if target.exists():
                row.update(model_facts(json.loads(target.read_text())))
                setting = next((s for s in identity.settings if s.name == "expect"), None)
                row["expect"] = expect_label(graphs[identity.entry], setting.origin) if setting else None
            rows.append(row)
    write(out, {"snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": inv.digest(),
                "spock_sha256": sha256(spock.read_bytes()), "built_from": (install / "build.txt").read_text().splitlines()[0],
                "identities": rows})


def blockers(f: dict[str, Any]) -> list[str]:
    """Every way one loaded identity is out of the slice, in a fixed order."""
    found = []
    if f["expect"] is not None:
        found.append("expect set (any value, including ok)")
    if f["invariants"] == 0:
        found.append("no invariants")
    if f["deadlock"]:
        found.append("deadlock checking (deadlock = false absent)")
    if f["assumptions_only"]:
        found.append("assumptions-only model")
    names = {"assumptions": "assumptions", "constraints": "constraints", "step_constraints": "step constraints",
             "inductive": "inductive invariants", "step_properties": "step properties",
             "fairness": "fairness", "refinements": "refinements", "rankings": "rankings",
             "closure": "machine closure", "covers": "covers", "symmetry": "symmetry"}
    found += [names[k] for k in LISTED if f[k]]
    if f["view"]:
        found.append("view")
    if f["terminal"]:
        found.append("terminal states")
    found += [f"temporal property: {c}" for c in sorted(set(f["properties"]), key=TEMPORAL.index)]
    return found


def best_sets(blocked: list[frozenset[str]], universe: list[str], size: int) -> tuple[int, list[str]]:
    """The set of `size` capabilities that admits the most identities, ties to the lexicographic first."""
    best: tuple[int, tuple[str, ...]] = (-1, ())
    for chosen in combinations(universe, size):
        have = set(chosen)
        admitted = sum(1 for b in blocked if b <= have)
        if admitted > best[0]:
            best = (admitted, chosen)
    return best[0], list(best[1])


def report(facts_path: Path, rows_path: Path, json_path: Path, md_path: Path) -> None:
    data = json.loads(facts_path.read_text())
    strict = {}
    for line in rows_path.read_text().splitlines():
        row = json.loads(line)
        if row["path"] == "certified_run":
            strict[row["identity"]] = row
    require(set(strict) == {i["identity"] for i in data["identities"]},
            "the strict rows are for other identities")  # guard: same_identities
    mismatches, blocked, passed, load_failures, refused = [], {}, [], [], []
    for f in data["identities"]:
        row = strict[f["identity"]]
        refusal = row["outcome"] == "unsupported" and SLICE_MESSAGE in row["detail"]
        if not f["loaded"]:
            load_failures.append(f["identity"])
            if row["outcome"] != "load_failure":
                mismatches.append([f["identity"], "no lowering here, but the CLI did not report a load failure"])
            continue
        found = blockers(f)
        if refusal:
            refused.append(f["identity"])
            blocked[f["identity"]] = found
            if not found:
                mismatches.append([f["identity"], "refused by the CLI, but no blocker was read from the model"])
        else:
            passed.append(f["identity"])
            if found:
                mismatches.append([f["identity"], f"past the slice in the CLI, but blockers read: {found}"])
    require(not mismatches, f"the reading disagrees with the CLI: {mismatches[:5]}")  # guard: agreement
    entry = {f["identity"]: f["entry"] for f in data["identities"]}
    capabilities = sorted({c for b in blocked.values() for c in b})
    table = []
    for c in capabilities:
        keys = [k for k, b in blocked.items() if c in b]
        sole = [k for k in keys if blocked[k] == [c]]
        table.append({"capability": c, "identities": len(keys), "files": len({entry[k] for k in keys}),
                      "sole_blocker": len(sole)})
    table.sort(key=lambda t: (-t["identities"], t["capability"]))
    overlap = {a: {b: sum(1 for x in blocked.values() if a in x and b in x) for b in capabilities if b != a}
               for a in capabilities}
    sets = [frozenset(b) for b in blocked.values()]
    cheapest = []
    for size in range(1, 7):
        admitted, chosen = best_sets(sets, capabilities, size)
        cheapest.append({"capabilities": size, "admitted": admitted, "of": len(sets), "add": chosen})
    after_slice = Counter(strict[k]["outcome"] for k in passed)
    after_detail = Counter(strict[k]["detail"].split("\n")[0][:100] for k in passed
                           if strict[k]["outcome"] != "engine_certificate")
    areas: dict[str, Counter] = {}
    for k in refused:
        areas.setdefault(entry[k].rsplit("/", 1)[0], Counter()).update(blocked[k])
    result = {
        "snapshot": data["snapshot"], "revision": data["revision"], "inventory_sha256": data["inventory_sha256"],
        "installation": {"spock_sha256": data["spock_sha256"], "built_from": data["built_from"]},
        "identities": len(data["identities"]), "refused_by_slice": len(refused),
        "past_the_slice": {"identities": len(passed), "by_strict_outcome": dict(sorted(after_slice.items())),
                           "why_not_certified": dict(sorted(after_detail.items()))},
        "by_directory": {a: {"identities": sum(1 for k in refused if entry[k].rsplit("/", 1)[0] == a),
                             "blockers": dict(sorted(c.items(), key=lambda x: (-x[1], x[0])))}
                         for a, c in sorted(areas.items())},
        "load_failures": len(load_failures),
        "validation": {"agreement": "every refusal has a blocker, every identity past the slice has none",
                       "mismatches": len(mismatches)},
        "blockers_per_identity": dict(sorted(Counter(len(b) for b in blocked.values()).items())),
        "capabilities": table, "overlap": overlap, "cheapest_additions": cheapest,
        "single_blocker": dict(sorted(Counter(b[0] for b in blocked.values() if len(b) == 1).items())),
        "files_refused": len({entry[k] for k in refused})}
    write(json_path, result)
    lines = [f"# Slice blockers, {data['snapshot']} snapshot ({data['revision'][:9]})", "",
             f"{len(refused)} of {len(data['identities'])} identities are refused by the invariant-only slice "
             f"({result['files_refused']} files); {len(passed)} got past it and {len(load_failures)} do not load.", "",
             "| capability | identities | files | only blocker |", "|---|---|---|---|"]
    lines += [f"| {t['capability']} | {t['identities']} | {t['files']} | {t['sole_blocker']} |" for t in table]
    lines += ["", "## Cheapest additions", "", "| capabilities added | identities admitted | which |", "|---|---|---|"]
    lines += [f"| {c['capabilities']} | {c['admitted']} of {c['of']} | {'; '.join(c['add'])} |" for c in cheapest]
    lines += ["", "## Blockers per identity", "", "| blockers | identities |", "|---|---|"]
    lines += [f"| {n} | {v} |" for n, v in result["blockers_per_identity"].items()]
    md_path.write_text("\n".join(lines) + "\n")
    print(f"{len(refused)} refused, {len(capabilities)} capabilities, 0 mismatches")


def main(argv: list[str]) -> None:
    if argv[:1] == ["facts"] and len(argv) == 4:
        attempts(Path(argv[1]), Path(argv[2]), Path(argv[3]))
    elif argv[:1] == ["report"] and len(argv) == 5:
        report(Path(argv[1]), Path(argv[2]), Path(argv[3]), Path(argv[4]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except InventoryError as error:
        sys.exit(f"slice: {error}")

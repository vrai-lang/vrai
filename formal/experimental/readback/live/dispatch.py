"""Installed only in the isolated read-back profile. No claim-writing authority."""
from __future__ import annotations

from collections.abc import Callable
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent


def try_keyed(work: Path, data: bytes, check: Callable[[Path, str], None],
              compare: Callable[[Path, dict[str, list[str]]], None]) -> dict | None:
    def compile_one(folder: Path, leaf: str) -> None:
        src = leaf + ".lean"
        shutil.copyfile(folder / src, work / src)
        check(work, leaf)
        if (work / "rust-run.json").read_bytes() != data:
            raise ValueError(f"input changed at {leaf}")
        if (work / (leaf + ".olean")).stat().st_size >= 64 * 1024**2:
            raise ValueError(f"oversize object at {leaf}")

    compile_one(ROOT, "ReadBackSelect")
    compare(work / "route-imports.json", json.loads((ROOT / "route.json").read_bytes()))
    route = (work / "route").read_text()
    if route == "plain":
        return None
    if route not in ("tail", "zero"):
        raise ValueError("unrecognized keyed proof selection")
    folder = ROOT / route
    proposed = (work / "expected.json").read_bytes()
    if json.loads(proposed)["model"] != route:
        raise ValueError("keyed selection mismatch")
    plan = json.loads((folder / "plan.json").read_bytes())
    if plan["local"][-2:] != ["RustSearchVerify", "ReadBackLiveAudit"]:
        raise ValueError("missing keyed verification endpoint")
    for leaf in plan["local"]:
        compile_one(folder, leaf)
    compare(work / "verified-imports.json", plan["imports"])
    findings = (work / "keyed-inventory.tsv").read_text().splitlines()
    statements = {row.split("\t", 1)[0] for row in findings if "\tstatement\t" in row}
    if (len(statements) != 12 or not {"F0029.RustSearch.Run.verified",
                                      "F0029.RustSearch.Run.outcome"} <= statements or
            any(row.split("\t", 2)[1] in ("opaque", "vacuous") for row in findings)):
        raise ValueError("missing keyed statement audit")
    checked = (work / "verified.json").read_bytes()
    if checked != proposed:
        raise ValueError("keyed verified and proposed results disagree")
    return json.loads(checked)

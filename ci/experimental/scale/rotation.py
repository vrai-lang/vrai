"""Source-profile preflight on the exact B0 installation. No claim writer."""
import json
import os
import re
import runpy
import sys
import time
from hashlib import sha256
from pathlib import Path

import chunks
import shards
from process_budget import Budget, Deadline, monitor


def wire(front: Path) -> str:
    # Keep B0's quotation and ordinary checker proof. Only row validation
    # and the final assembly are split out for the scale experiment.
    raw = (front / "B0V1Kernel.lean").read_bytes()
    if sha256(raw).hexdigest() != "4ef24534d09e7705d4d9a91176b06bec7224d1830e84a472095a8b6558fdc5f5":
        raise ValueError("unexpected B0 kernel source")
    pre, _ = raw.decode().split("\ntheorem established : CheckedPacket contract")
    return pre + """
def capture := proposedPacket
#print axioms checked
end Kernel
end F0029.RustSearch
"""


HERE = Path(__file__).resolve().parent
SCALE = HERE.parents[2] / "formal/experimental/scale"


def extended(base: dict[str, list[str]], additions: dict[str, str]) -> dict[str, list[str]]:
    """Require the frozen graph as a subgraph through Wire, plus checked proof modules."""
    if (base.keys() & additions.keys()) != {"B0V1Kernel"}:
        raise ValueError("shadowed shared B0 imports")
    edges = base.copy()
    for name, text in additions.items():
        deps = re.findall(r"^import ([\w.]+)$", text, re.M)
        edges[name] = sorted({d for d in deps if d.split(".")[0] not in {"Lean", "Std", "Init"}})
    if edges["Wire"] != base["B0V1Kernel"]:
        raise ValueError("changed B0 quotation dependencies")
    reachable = set()
    todo = ["RustSearchVerify"]
    while todo:
        name = todo.pop()
        if name in reachable:
            continue
        if name not in edges or name.startswith(("Pipeline.Surface.Tr", "Pipeline.Surface.Verify")):
            raise ValueError(f"unexpected source dependency {name}")
        reachable.add(name)
        todo.extend(edges[name])
    if reachable != edges.keys():
        raise ValueError("incomplete verified closure")
    return edges


def library() -> dict[str, str]:
    """Narrow imports to the standalone shared validators and quotation."""
    result = {}
    for name in ("Unique", "ExactDecode", "ScaleInput", "Indexed", "Chunks", "Schedule",
                 "ScaleRows", "BoundRows", "Positions", "SourceIndex", "SourcePacket"):
        parent = {"ScaleInput": HERE, "ScaleRows": SCALE.parent / "f0029",
                  "SourcePacket": SCALE / "b0"}.get(name, SCALE)
        src = "RustSearchChunks" if name == "ScaleRows" else name
        text = (parent / f"{src}.lean").read_text()
        for old, new in (("RustSearch", "RustSearchValidation"),
                         ("RustSearchQuote", "RustSearchQuotation"),
                         ("RustSearchChunks", "ScaleRows")):
            text = text.replace(f"import {old}\n", f"import {new}\n")
        result[name] = text
    return result


def build(out: Path) -> None:
    shared = out / "imports"
    shared.mkdir(mode=0o700)
    os.chdir(shared)
    checker = out / "install/checker"
    budget = Budget(time.monotonic(), (checker / "tools").read_text().strip(),
                    f"{shared}:{checker / 'modules'}")
    for name, text in library().items():
        Path(name + ".lean").write_text(text)
        budget.phase(name, [name])
        print(Path(name + ".log").read_text().strip())
    budget.check()
    print("B0_SUPPORT", budget.elapsed(), budget.peak + monitor())


CORE = {
    "CorePlan": ["exactTree", "globalCheck"],
    "CoreBind": ["exactOrder"],
    "Mapping": ["mapped"],
    "Translated": ["exactModel", "orderedTree", "translated"],
}


def core_groups(n: int) -> dict[str, str]:
    """Only checkParts may advance the offset. Never check a leftover tail as a whole."""
    if n < 1:
        raise ValueError("empty core plan")
    widths = [min(32, n - i) for i in range(0, n, 32)]
    workers = min(2, len(widths))
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    result = {}
    for i in range(workers):
        ids = range(i, len(widths), workers)
        body = [f"theorem corePart{k} : Certificate.block planCore.1 table {k * 32} {widths[k]}"
                " = true := by decide +kernel" for k in ids]
        result[f"CoreGroup{i}"] = chunks.module(["import CorePlan"] + header + body,
                                              [f"corePart{k}" for k in ids])
    proof = "coreEnd"
    for i in reversed(range(len(widths))):
        proof = f"(Certificate.checkParts {widths[i]} corePart{i} {proof})"
    result["CoreJoin"] = chunks.module([f"import {k}" for k in result] + header + [
        f"theorem exhausted : table.toList.drop {n} = [] := by decide +kernel",
        f"theorem coreEnd : Certificate.remaining planCore.1 table {n} = true := by",
        "  rw [Certificate.remaining, exhausted]", "  rfl",
        "theorem coreAll : Certificate.remaining planCore.1 table 0 = true :=",
        f"  {proof}",
    ], ["exhausted", "coreEnd", "coreAll"])
    return result


def additions(n: int, front: Path) -> dict[str, str]:
    proof = {"Wire": wire(front)}
    proof.update(shards.generate(n, 2, True, width=16))
    for name in dict.fromkeys([*shards.DRIVER, *CORE]):
        if name not in ("Wire", "Complete"):
            folder = "b0" if name in CORE or name == "Loaded" else "driver"
            proof[name] = (SCALE / folder / f"{name}.lean").read_text()
    proof.update(shards.source_groups(n))
    proof.update(core_groups(n))
    proof["B0V1Kernel"] = (SCALE / "b0/B0V1Kernel.lean").read_text()
    return proof


def phases(names: list[str]) -> list[list[str]]:
    groups = [key for key in names if key.startswith("Group")]
    source = [key for key in names if key.startswith("SourceGroup")]
    core = [key for key in names if key.startswith("CoreGroup")]
    return [["B0V1Select"], ["Seed"], ["Wire", *groups], ["Join"], ["Attach"],
            ["Mapping", "RowCount", "CorePlan"], ["Loaded", "Shape", "SourceSeed"],
            ["CoreBind"], core, ["CoreJoin", *source], ["SourceJoin"], ["Independent", "Translated"],
            ["B0V1Kernel"], ["RustSearchVerify"], ["B0V1Audit"]]


def run(out: Path, root: Path, n: int, *, ir_only: bool = False) -> None:
    """An IR-only timing after a selector stop cannot proceed to B0 or produce a claim."""
    start = time.monotonic()
    checker = out / "install/checker"
    front = checker / "front/source"
    driver = runpy.run_path(str(checker / "rust_search_check.py"))
    plan = json.loads((front / "plan.json").read_bytes())
    data = (root / "rust-run.json").read_bytes()
    digest = sha256(data).hexdigest()
    if re.findall(rf"ROTATION {n} \d+ (\w+) ", (out / "capture.log").read_text()) != [digest]:
        raise ValueError("unexpected capture")
    mode = "IR_ONLY" if ir_only else "B0"
    wd = root / ("ir-costs" if ir_only else "probe")
    wd.mkdir(mode=0o700)
    os.chdir(wd)
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    budget = Budget(start, (checker / "tools").read_text().strip(),
                    f"{wd}:{out / 'imports'}:{checker / 'modules'}")
    if ir_only:
        proof = shards.generate(n, 2, True, width=16)
        stages = [["Seed"], [k for k in proof if k.startswith("Group")], ["Join"]]
    else:
        proof = additions(n, front)
        expected = extended(plan["verified"], {**library(), **proof})
        for leaf in ("B0V1Select", "RustSearchVerify", "B0V1Audit"):
            proof[leaf] = (front / (leaf + ".lean")).read_text()
        stages = phases(list(proof))
    if sorted(sum(stages, [])) != sorted(proof):
        raise ValueError("missing or duplicate phase")
    pins = {packet: digest}
    for name, text in proof.items():
        file = Path(name + ".lean")
        file.write_text(text)
        pins[file] = sha256(text.encode()).hexdigest()
    print(mode + "_START", n, digest)
    for group in stages:
        shards.intact(pins)
        label = group[0]
        emit = label not in ("B0V1Select", "B0V1Audit")
        try:
            budget.phase(label, group, emit=emit)
        except Exception:
            print(mode + "_STOP", n, digest, label, budget.elapsed(), budget.peak + monitor())
            raise
        for name in group:
            log = Path(name + ".log").read_text()
            if "sorry" in log:
                raise ValueError(f"unchecked proof in {name}")
            if emit:
                obj = Path(name + ".olean")
                pins[obj] = shards.fingerprint(obj)
            if name == "B0V1Select":
                driver["compiled_imports"](wd / "selection-imports.json", plan["selection"])
                if Path("route").read_text() != "vrai.b0-source/1":
                    raise ValueError("outside B0 source profile")
                proposed = Path("proposal.json").read_bytes()
                result = json.loads(proposed)
                if result["result"] != {"kind": "closure", "entries": n}:
                    raise ValueError("unexpected B0 proposal")
                print("B0_PROPOSAL", result, digest)
            elif name == "B0V1Audit":
                driver["compiled_imports"](wd / "verified-imports.json", expected)
                if (Path("contract").read_text() != "vrai.b0-source/1" or
                        Path("verified.json").read_bytes() != proposed):
                    raise ValueError("wrong B0 verdict or contract")
                print("B0_IMPORTS", len(expected))
            elif name == "RustSearchVerify":
                chunks.audit(log, ["verified"], "F0029.RustSearch.Run")
            elif name in ("Wire", "B0V1Kernel"):
                endpoint = "checked" if name == "Wire" else "established"
                chunks.audit(log, [endpoint], "F0029.RustSearch.Kernel")
            elif name == "Join":
                chunks.audit(log, ["covered", "verified"])
            elif name == "Loaded":
                chunks.audit(log, ["agreement", "loaded", "inventory", "layout"])
            elif name in CORE:
                chunks.audit(log, CORE[name])
            elif name in shards.DRIVER:
                shards.driver_audit(name, log)
            else:
                chunks.audit(log, re.findall(r"^#print axioms (\w+)$", proof[name], re.M))
            print(log.strip())
    shards.intact(pins)
    if (root / "rust-run.json").read_bytes() != data or Path("claim.json").exists():
        raise ValueError("changed packet or unexpected claim")
    budget.check()
    print("IR_ONLY_END" if ir_only else "B0_VERIFIED", n, digest, budget.elapsed(), budget.peak + monitor())


def selection_costs(out: Path) -> bool:
    """Separate diagnostic budget. Never supply its files to a verifier."""
    start = time.monotonic()
    checker = out / "install/checker"
    wd = out / "selection-costs"
    wd.mkdir(mode=0o700)
    os.chdir(wd)
    data = (out / "rust-run.json").read_bytes()
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    Path("SelectionCosts.lean").write_bytes((HERE / "SelectionCosts.lean").read_bytes())
    budget = Budget(start, (checker / "tools").read_text().strip(), str(checker / "modules"))
    try:
        budget.phase("selector-costs", ["SelectionCosts"], emit=False)
        budget.check()
        complete = True
    except Deadline:
        complete = False
    finally:
        if Path("selector-phases").exists():
            for line in Path("selector-phases").read_text().splitlines():
                print("SELECTOR", line)
    if packet.read_bytes() != data or (out / packet).read_bytes() != data:
        raise ValueError("changed profiling input")
    print("SELECTOR_END", complete, sha256(data).hexdigest(), budget.elapsed(), budget.peak + monitor())
    return complete


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve()
    try:
        measured = selection_costs(base)
    finally:
        build(base)
        run(base, base / "control", 2)
    if not measured:
        run(base, base, 625, ir_only=True)
        raise SystemExit(124)
    run(base, base, 625)

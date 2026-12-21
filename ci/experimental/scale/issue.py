"""Sole closure provider in a private, source-only B0 installation."""
from contextlib import chdir
from hashlib import sha256
import json
from pathlib import Path
import re
import time
from typing import Callable

import chunk_plan as plan
from process_budget import Budget, monitor

CONTRACT = "vrai.b0-source/1"
IR_WIDTH = 16


def require_used(n: int, pairs: list[tuple[str, str]]) -> None:
    """B0V1Inventory follows the proof term of Run.verified, not just imports."""
    owners = dict(pairs)
    if len(owners) != len(pairs):
        raise ValueError("duplicate compiled constant")
    need = {"joined": "Attach", "accepted": "Join", "independent": "Independent",
            "translated": "Translated", "sourceAll": "SourceJoin", "coreAll": "CoreJoin",
            "exactColumns": "ColumnPlan"}
    for name, owner, width, workers in (("part", "Group", IR_WIDTH, 2),
                                       ("corePart", "CoreGroup", 32, 2),
                                       ("sourcePart", "SourceGroup", 32, 2)):
        for k in range((n + width - 1) // width):
            need[f"{name}{k}"] = f"{owner}{k % workers}"
    required = {"F0029.Indexed.Sample." + k: v for k, v in need.items()}
    required["F0029.SourceColumns.piece"] = "SourceColumns"
    required["F0029.B0.source_agrees"] = "ScaleAgreement"
    required["F0029.B0.diagnose_iff"] = "ScaleAgreement"
    required["F0029.RustSearch.Kernel.proposedPacket"] = "Wire"
    required["F0029.RustSearch.Kernel.checked"] = "Ordinary"
    required["F0029.RustSearch.Kernel.established"] = "B0V1Kernel"
    for name, module in required.items():
        if owners.get(name) != module:
            raise ValueError(f"absent from Run.verified: {module}.{name}")


def dynamic(n: int) -> dict[str, str]:
    return {**plan.generate(n, 2, True, width=IR_WIDTH), **plan.source_groups(n, columns=True),
            **plan.core_groups(n, workers=2)}


def check_leaf(name: str, text: str, log: str) -> None:
    if name == "RustSearchVerify":
        plan.audit(log, ["verified"], "F0029.RustSearch.Run")
    elif name in ("Ordinary", "B0V1Kernel"):
        plan.audit(log, ["checked" if name == "Ordinary" else "established"],
                   "F0029.RustSearch.Kernel")
    else:
        plan.audit(log, re.findall(r"^#print axioms (\w+)$", text, re.M))


def schedule(proof: dict[str, str]) -> list[list[list[str]]]:
    """Each batch is a barrier. Each lane runs in order and waits for
    same-batch imports to complete and pass their individual audits.
    """
    source = ["SourceGroup1"] if "SourceGroup1" in proof else []
    core = ["CoreGroup1"] if "CoreGroup1" in proof else []
    ir = ["Group1"] if "Group1" in proof else []
    batches = [
        [["Wire"], ["Seed"]],
        [["PacketInput"]],
        [["Ordinary", "CorePlan", "CoreGroup0"],
         ["Group0", "Mapping", "SourceSeed", "ColumnPlan", "SourceGroup0", *core],
         [*ir, "Join", "Attach", "Loaded", *source]],
        [["CoreBind"], ["RowCount", "Shape"], ["CoreJoin", "SourceJoin", "Independent"]],
        [["Translated"]],
        [["B0V1Kernel"]],
        [["RustSearchVerify"]],
        [["B0V1Audit"]],
    ]
    if sorted(key for group in batches for lane in group for key in lane) != sorted(proof):
        raise ValueError("missing or duplicate proof stage")
    return batches


def prove(checker: Path, work: Path, data: bytes, compiled_imports: Callable) -> dict:
    budget = Budget(time.monotonic(), (checker / "tools").read_text().strip(),
                    f"{work}:{checker / 'modules'}")
    with chdir(work):
        try:
            return checked(checker / "front/source", data, compiled_imports, budget)
        finally:
            print("VERIFY_COST", sha256(data).hexdigest(), budget.elapsed(), budget.peak + monitor())


def checked(front: Path, data: bytes, compiled_imports: Callable, budget: Budget) -> dict:
    spec = json.loads((front / "plan.json").read_bytes())
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    pins = {packet: sha256(data).hexdigest()}

    def read(name: str) -> str:
        return (front / (name + ".lean")).read_text()

    def stage(name: str, text: str) -> None:
        file = Path(name + ".lean")
        with file.open("xb") as f:
            f.write(text.encode())
        pins[file] = sha256(text.encode()).hexdigest()

    stage("B0V1Select", read("B0V1Select"))
    budget.phase("B0V1Select", ["B0V1Select"], emit=False)
    compiled_imports(Path("selection-imports.json"), spec["selection"])
    if Path("route").read_text() != CONTRACT:
        raise ValueError("outside isolated B0 source installation")
    proposal = Path("proposal.json").read_bytes()
    result = json.loads(proposal)["result"]
    n = result.get("entries")
    if type(n) is not int or n < 2 or result != {"kind": "closure", "entries": n}:
        raise ValueError("experiment requires a nontrivial closure")
    proof = {name: read(name) for name in spec["static"]}
    proof.update(dynamic(n))
    expected = plan.extended(spec["verified"], proof, spec["library"])
    for leaf in ("RustSearchVerify", "B0V1Audit"):
        proof[leaf] = read(leaf)
    batches = schedule(proof)
    for name, text in proof.items():
        stage(name, text)

    def audited(name: str) -> None:
        log = Path(name + ".log").read_text()
        print(log.strip())
        if name != "B0V1Audit":
            obj = Path(name + ".olean")
            pins[obj] = plan.fingerprint(obj)
            check_leaf(name, proof[name], log)
        elif "sorry" in log:
            raise ValueError("incomplete audit")

    for lanes in batches:
        budget.tracks(lanes[0][0], lanes, expected, emit=lanes != [["B0V1Audit"]],
                      before=lambda: plan.intact(pins), after=audited)
    plan.intact(pins)
    compiled_imports(Path("verified-imports.json"), expected)
    require_used(n, json.loads(Path("verified-constants.json").read_bytes()))
    print("CHUNKS_USED", n, len(expected), pins[packet])
    verified = Path("verified.json").read_bytes()
    if verified != proposal or Path("contract").read_text() != CONTRACT:
        raise ValueError("source proposal and issuing theorem disagree")
    budget.check()
    return dict(contract=CONTRACT, **json.loads(verified))

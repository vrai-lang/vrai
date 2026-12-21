"""Source generation and checks shared by the hosted probes and isolated driver."""
import re
from hashlib import sha256
from pathlib import Path

WIDTH = 64
THREADS = 2
LIMIT_KIB = 7 * 1024**2
WALL = 90


def audit(text: str, expected: list[str], namespace: str = "F0029.Indexed.Sample") -> None:
    reports = re.findall(
        rf"'{re.escape(namespace)}\.(\w+)' (?:depends on axioms:\s*\[([^\]]+)\]"
        r"|does not depend on any axioms)$", text, re.M)
    if sorted(name for name, _ in reports) != sorted(expected) or "sorry" in text:
        raise ValueError("missing, repeated or incomplete proof")
    for name, axs in reports:
        if axs and set(axs.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected dependency for {name}: {axs}")


def stop(peak: int, monitor: int, elapsed: float) -> str | None:
    if peak + monitor > LIMIT_KIB:
        return "memory"
    return "timeout" if elapsed > WALL else None


def packet(fast: bool = False, width: int = WIDTH) -> list[str]:
    literal = "uniqueIR%" if fast else "indexedIR%"
    return [
        "import Schedule", "namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 64000000", "set_option Elab.async false",
        # Only the stock kernel consumes this literal. Code generation for
        # the 5000-row definition exceeded the pinned recursion limit.
        'run_cmd do mark "begin"', f"noncomputable def d : Proposal := {literal} {width}",
        'run_cmd do mark "ready"', "set_option Elab.async true",
    ]


def block(i: int, full: bool = True) -> str:
    work = "piece" if full else "localOnly"
    return f"theorem part{i} : {work} d {i} = true := by decide +kernel"


def assembly(parts: list[str]) -> list[str]:
    rest = f"(endSuffix (d := d) (k := {len(parts)}) rfl)"
    for part in reversed(parts):
        rest = f"(F0029.Indexed.cons {part} {rest})"
    return [
        "theorem accepted : ∃ c, SpockIR.Ctx.load d.program = .ok c ∧",
        "    CertifiedRun.cover c d.rows = .ok () :=",
        f"  accepts (d := d) rfl (by decide +kernel) {rest}",
        "theorem covered : ∃ c, SpockIR.Ctx.load d.program = .ok c ∧",
        "    CertifiedRun.CoverOK c d.rows :=",
        "  by",
        "    obtain ⟨c, load, h⟩ := accepted",
        "    exact ⟨c, load, CertifiedRun.cover_ok h⟩",
        "theorem verified : ∃ c, SpockIR.Ctx.load d.program = .ok c ∧",
        "    (∀ x, Pipeline.Lowering.IRReach c x → x ∈ d.rows) ∧",
        "    Pipeline.Lowering.IRSafe c := safety (d := d) covered",
    ]


def module(lines: list[str], reports: list[str]) -> str:
    lines.extend(f"#print axioms {name}" for name in reports)
    lines.append("end F0029.Indexed.Sample")
    return "\n".join(lines) + "\n"


def source_groups(n: int, *, columns: bool = False) -> dict[str, str]:
    """Split the independent proof. The kernel checks the final block count."""
    if n < 1:
        raise ValueError("empty source cover")
    size = (n + 31) // 32
    count = min(2, size)
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    parts = [f"sourcePart{i}" for i in range(size)]
    result = {}
    inputs = ["import SourceSeed"]
    proof = "by decide +kernel"
    if columns:
        inputs.append("import ColumnPlan")
        proof = ("SourceColumns.piece selected.property.1 selected.property.2 "
                 "exactColumns (by decide +kernel)")
    for i in range(count):
        ids = range(i, size, count)
        statements = [
            f"theorem {parts[k]} : SourceIndex.piece packet.graph packet.id.model "
            f"proposed {k} = true := {proof}" for k in ids
        ]
        result[f"SourceGroup{i}"] = module(
            inputs + header + statements, [parts[k] for k in ids])
    rest = f"(SourceIndex.endSuffix (p := proposed) (k := {size}) rfl)"
    for part in reversed(parts):
        rest = f"(SourceIndex.cons {part} {rest})"
    imports = [f"import {k}" for k in result]
    result["SourceJoin"] = module(imports + header + [
        "theorem sourceAll : SourceIndex.suffix packet.graph packet.id.model proposed 0 :=",
        f"  {rest}",
    ], ["sourceAll"])
    return result


def generate(n: int, count: int, fast: bool = False, *, width: int = WIDTH) -> dict[str, str]:
    if n < 1 or width < 1 or not 1 <= count <= 4:
        raise ValueError("out of range")
    size = (n + width - 1) // width
    count = min(count, size)
    parts = [f"part{i}" for i in range(size)]
    result = {"Seed": module(packet(fast, width), [])}
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    imports = []
    for i in range(count):
        name = f"Group{i}"
        ids = range(i, size, count)
        result[name] = module(["import Seed"] + header + [block(k) for k in ids],
                                     [parts[k] for k in ids])
        imports.append(f"import {name}")
    result["Join"] = module(imports + header + assembly(parts),
                                    ["covered", "verified"])
    return result


def fingerprint(path: Path) -> str:
    with path.open("rb") as f:
        h = sha256()
        for buf in iter(lambda: f.read(1024 * 1024), b""):
            h.update(buf)
        return h.hexdigest()


def intact(files: dict[Path, str]) -> None:
    for path, old in files.items():
        if fingerprint(path) != old:
            raise ValueError(f"changed during measurement: {path}")


def extended(base: dict[str, list[str]], additions: dict[str, str],
             library: dict[str, list[str]] | None = None) -> dict[str, list[str]]:
    """Require the frozen graph as a subgraph through Wire, plus checked proof modules."""
    if (base.keys() & additions.keys()) != {"B0V1Kernel"}:
        raise ValueError("shadowed shared B0 imports")
    library = library or {}
    if library.keys() & (base.keys() | additions.keys()):
        raise ValueError("shadowed shared library")
    edges = {**base, **library}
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


CORE = {
    "CorePlan": ["exactTree", "globalCheck"],
    "CoreBind": ["exactOrder"],
    "Mapping": ["mapped"],
    "Translated": ["exactModel", "orderedTree", "translated"],
}


def core_groups(n: int, *, workers: int = 1) -> dict[str, str]:
    """Only checkParts may advance the offset. Never check a leftover tail as a whole."""
    if n < 1 or workers not in (1, 2):
        raise ValueError("invalid core plan")
    widths = [min(32, n - i) for i in range(0, n, 32)]
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    result = {}
    for i in range(min(workers, len(widths))):
        ids = range(i, len(widths), workers)
        body = [f"theorem corePart{k} : Certificate.block planCore.1 table {k * 32} {widths[k]}"
                " = true := by decide +kernel" for k in ids]
        result[f"CoreGroup{i}"] = module(["import CorePlan"] + header + body,
                                        [f"corePart{k}" for k in ids])
    proof = "coreEnd"
    for i in reversed(range(len(widths))):
        proof = f"(Certificate.checkParts {widths[i]} corePart{i} {proof})"
    result["CoreJoin"] = module([f"import {k}" for k in result] + header + [
        f"theorem exhausted : table.toList.drop {n} = [] := by decide +kernel",
        f"theorem coreEnd : Certificate.remaining planCore.1 table {n} = true := by",
        "  rw [Certificate.remaining, exhausted]", "  rfl",
        "theorem coreAll : Certificate.remaining planCore.1 table 0 = true :=",
        f"  {proof}",
    ], ["exhausted", "coreEnd", "coreAll"])
    return result


def phases(names: list[str]) -> list[list[str]]:
    groups = [key for key in names if key.startswith("Group")]
    source = [key for key in names if key.startswith("SourceGroup")]
    core = [key for key in names if key.startswith("CoreGroup")]
    return [["B0V1Select"], ["Seed"], ["Wire", *groups], ["PacketInput", "Join"], ["Ordinary", "Attach"],
            ["Mapping", "RowCount", "Loaded"], ["SourceSeed", "Shape", "CorePlan"],
            ["CoreBind"], [*core, *source], ["CoreJoin", "SourceJoin"],
            ["Independent", "Translated"],
            ["B0V1Kernel"], ["RustSearchVerify"], ["B0V1Audit"]]

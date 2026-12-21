"""One fresh packet object, independent Lean processes, mandatory kernel join."""
import os
import re
import sys
import time
from hashlib import sha256
from pathlib import Path

import chunks
from bench import captures
from process_budget import Budget, Deadline, monitor


DRIVER = {
    "Wire": [],
    "Attach": ["joined", "crossedProgram", "crossedRows"],
    "Loaded": ["agreement", "loaded"],
    "RowCount": ["nonempty", "counted"],
    "Shape": ["distinct", "shape"],
    "Mapping": ["mapped", "exactTree"],
    "Translated": ["translated"],
    "SourceSeed": ["sourceExact", "sourceStarts", "wrongTarget", "missingTarget",
                   "invalidTarget", "extraTarget"],
    "Independent": ["independent"],
    "Complete": ["checked"],
}


def driver_audit(name: str, log: str) -> None:
    chunks.audit(log, DRIVER[name])


def driver_sources(checker: Path) -> dict[str, str]:
    """Compile the installed Components definition and quotation unchanged.

    Stop before its monolithic proof and controls. This diagnostic never
    writes to the installation or creates a claim.
    """
    path = checker / "RustSearchKernel.lean"
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != "1204fb2d1ad6a654ddfaa84f347f8537366a0701efb08d9ed76d674c56a9c2b2":
        raise ValueError("unexpected installed row consumer")
    pre, _ = raw.decode().split("\ntheorem checked : Components capture.")
    result = {"Wire": pre + "\nend F0029.RustSearch.Kernel\n"}
    directory = Path(__file__).resolve().parents[3] / "formal/experimental/scale/driver"
    for name in DRIVER:
        if name != "Wire":
            result[name] = (directory / f"{name}.lean").read_text()
    return result


def source_groups(n: int) -> dict[str, str]:
    """Split the independent proof. The kernel checks the final block count."""
    if n < 1:
        raise ValueError("empty source cover")
    size = (n + 31) // 32
    count = min(2, size)
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    parts = [f"sourcePart{i}" for i in range(size)]
    result = {}
    for i in range(count):
        ids = range(i, size, count)
        statements = [
            f"theorem {parts[k]} : SourceIndex.piece packet.graph packet.id.model "
            f"proposed {k} = true := by decide +kernel" for k in ids
        ]
        result[f"SourceGroup{i}"] = chunks.module(
            ["import SourceSeed"] + header + statements, [parts[k] for k in ids])
    rest = f"(SourceIndex.endSuffix (p := proposed) (k := {size}) rfl)"
    for part in reversed(parts):
        rest = f"(SourceIndex.cons {part} {rest})"
    imports = [f"import {k}" for k in result]
    result["SourceJoin"] = chunks.module(imports + header + [
        "theorem sourceAll : SourceIndex.suffix packet.graph packet.id.model proposed 0 :=",
        f"  {rest}",
    ], ["sourceAll"])
    return result


def generate(n: int, count: int, fast: bool = False, *, width: int = chunks.WIDTH) -> dict[str, str]:
    if n < 1 or width < 1 or not 1 <= count <= 4:
        raise ValueError("out of range")
    size = (n + width - 1) // width
    count = min(count, size)
    parts = [f"part{i}" for i in range(size)]
    result = {"Seed": chunks.module(chunks.packet(fast, width), [])}
    header = ["namespace F0029.Indexed.Sample", "set_option maxRecDepth 32768",
              "set_option maxHeartbeats 64000000", "set_option Elab.async false"]
    imports = []
    for i in range(count):
        name = f"Group{i}"
        ids = range(i, size, count)
        result[name] = chunks.module(["import Seed"] + header + [chunks.block(k) for k in ids],
                                     [parts[k] for k in ids])
        imports.append(f"import {name}")
    result["Join"] = chunks.module(imports + header + chunks.assembly(parts),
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


def execute(root: Path, n: int, count: int, fast: bool, driver: bool = False) -> None:
    start = time.monotonic()
    checker = root / "build/install/checker"
    data = captures(root)[n]
    digest = sha256(data).hexdigest()
    mode = "driver" if driver else "unique" if fast else "split"
    wd = root / "captures" / str(n) / f"{mode}-{count}"
    wd.mkdir(mode=0o700)
    os.chdir(wd)
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    proof = generate(n, count, fast)
    if driver:
        proof.update(driver_sources(checker))
        proof.update(source_groups(n))
    pins = {packet: digest}
    for name, text in proof.items():
        source = Path(name + ".lean")
        source.write_text(text)
        pins[source] = sha256(text.encode()).hexdigest()
    budget = Budget(start, (checker / "tools").read_text().strip(),
                    f"{wd}:{root / 'imports'}:{checker / 'modules'}")
    groups = [name for name in proof if name.startswith("Group")]
    print("START", n, count, len(groups), digest, mode)
    phases = [("seed", ["Seed"]), ("groups", groups), ("join", ["Join"])]
    if driver:
        for name in DRIVER:
            phases.append((name, [name]))
            if name == "SourceSeed":
                phases.append(("source-groups", [k for k in proof if k.startswith("SourceGroup")]))
                phases.append(("source-join", ["SourceJoin"]))
    outcome = "PROVED"
    try:
        for stage, modules in phases:
            intact(pins)
            emit = stage != phases[-1][0]
            budget.phase(stage, modules, emit=emit)
            for name in modules:
                log = Path(name + ".log").read_text()
                expected = re.findall(r"^#print axioms (\w+)$", proof[name], re.M)
                chunks.audit(log, expected)
                if stage == "join":
                    chunks.audit(log, ["covered", "verified"])
                    print(log.strip())
                elif stage == "source-join":
                    chunks.audit(log, ["sourceAll"])
                    print(log.strip())
                elif stage in DRIVER:
                    driver_audit(name, log)
                    print(log.strip())
                if emit:
                    obj = Path(name + ".olean")
                    pins[obj] = fingerprint(obj)
        budget.check()
    except Deadline:
        outcome = "TIMEOUT"
    intact(pins)
    if packet.read_bytes() != data or (wd.parent / "rust-run.json").read_bytes() != data:
        raise ValueError("Rust packet changed")
    elapsed = budget.elapsed()
    if elapsed > chunks.WALL:
        outcome = "TIMEOUT"
    total = budget.peak + monitor()
    if total > chunks.LIMIT_KIB:
        raise MemoryError("aggregate RSS over budget")
    print("SHARDS", n, count, len(groups), outcome, digest, f"{elapsed:.6f}",
          f"{budget.cpu:.6f}", budget.peak, monitor(), total, mode)
    if outcome == "TIMEOUT":
        raise SystemExit(124)


if __name__ == "__main__":
    if sys.argv[4:] not in ([], ["unique"], ["driver"]):
        raise ValueError("unexpected mode")
    execute(Path(sys.argv[1]).resolve(), int(sys.argv[2]), int(sys.argv[3]),
            bool(sys.argv[4:]), sys.argv[4:] == ["driver"])

"""Experimental #576 grammar admission pilot. No proof or trial results."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns
from typing import Callable, TypeVar

TABLE_SHA = "a8ca86aba5cc55ab2ab30514fe845508da0e5576ae6ae571c19edb8760ff37d4"
LABEL_ERROR = "a1 is an atom of the model; a spec can't name atoms"
T = TypeVar("T")


@dataclass(frozen=True)
class Probe:
    name: str
    data: bytes


def inventory(table: Path, inputs: Path) -> list[Probe]:
    data = table.read_bytes()
    if sha256(data).hexdigest() != TABLE_SHA:
        raise ValueError("unexpected #576 inventory")
    entries = list(csv.DictReader(data.decode().splitlines(), delimiter="\t"))
    names = [row["probe"] + ".spock" for row in entries]
    if (len(names) != 108 or len(set(names)) != 108
            or set(names) != {p.name for p in inputs.glob("*.spock")}):
        raise ValueError("expected exactly 108 distinct development probes")
    probes = []
    for row, name in zip(entries, names, strict=True):
        path = inputs / name
        raw = path.read_bytes()
        if path.is_symlink() or sha256(raw).hexdigest() != row["source_sha256"]:
            raise ValueError(f"changed source {name}")
        probes.append(Probe(row["probe"], raw))
    return probes


def parallel(probes: list[Probe], workers: int, action: Callable[[Probe], T]) -> dict[str, T]:
    if workers not in (1, 2):
        raise ValueError("use one or two workers")
    names = [p.name for p in probes]
    if not names or len(names) != len(set(names)):
        raise ValueError("empty or duplicate probe assignment")
    # map preserves inventory order and propagates worker failures.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return dict(zip(names, pool.map(action, probes), strict=True))


def export(probe: Probe, binary: Path, root: Path) -> dict:
    work = root / probe.name
    work.mkdir(mode=0o700)
    path = work / (probe.name + ".spock")
    path.write_bytes(probe.data)
    start = monotonic_ns()
    raw = subprocess.check_output([binary, path.name], cwd=work, timeout=45,
                                  stderr=subprocess.PIPE)
    elapsed = monotonic_ns() - start
    graph = json.loads(raw)
    if graph["entry"] != path.name or "error" in graph or path.read_bytes() != probe.data:
        raise ValueError(f"invalid export {path.name}")
    result = graph["lowered"]["sample"]
    expected = LABEL_ERROR if probe.name == "actor-label" else None
    if result != expected:
        raise ValueError(f"unexpected lowering {path.name}")
    (work / "surface.json").write_bytes(raw)
    return dict(source_sha256=sha256(probe.data).hexdigest(), wall_ns=elapsed,
                lowering="accepted" if result is None else "rejected")


def capture(table: Path, inputs: Path, binary: Path, root: Path, workers: int) -> dict:
    probes = inventory(table, inputs)
    binary = binary.resolve(strict=True)
    root.mkdir(mode=0o700)
    start = monotonic_ns()
    rows = parallel(probes, workers, lambda p: export(p, binary, root))
    print(f"Rust lowering: 107 accepted, actor-label rejected, {workers} worker(s), "
          f"{(monotonic_ns() - start) / 1e9:.3f} seconds")
    return rows


if __name__ == "__main__":
    results = capture(*(Path(a) for a in sys.argv[1:5]), int(sys.argv[5]))
    (Path(sys.argv[4]) / "lowering.json").write_text(json.dumps(results, indent=2) + "\n")

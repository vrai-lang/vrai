"""Profile stock row terms and decoder uniqueness outside every timed verdict."""
import os
import re
import sys
import time
from pathlib import Path

import chunks
from bench import captures
from process_budget import Budget, monitor

HERE = Path(__file__).resolve().parent
TERMS = {
    "properties": "eachRow properties",
    "good": "eachRow CertifiedRun.good",
    "action": "eachRow actionOnly",
    "local": "localOnly",
    "edges": "edges",
    "combined": "piece",
}


def rows(n: int) -> str:
    lines = [(HERE / "Costs.lean").read_text(), 'run_cmd do mark "start"']
    for label, term in TERMS.items():
        for i in range((n + chunks.WIDTH - 1) // chunks.WIDTH):
            lines.append(f"example : {term} d {i} = true := by decide +kernel")
        lines.append(f'run_cmd do mark "{label}"')
    return "\n".join(lines + ["end F0029.Indexed.Sample", ""])


def decoder_record(n: int, log: str) -> str:
    record = log.strip()
    if not re.fullmatch(rf"SPECIALIZED {n} [0-9]+ duplicate-rejected\n"
                        rf"UNIQUE {n} [0-9]+ [0-9]+ [0-9]+ rejected", record):
        raise ValueError(log[:500])
    return record


def execute(root: Path, n: int, name: str, seed_name: str) -> None:
    start = time.monotonic()
    data = captures(root)[n]
    checker = root / "build/install/checker"
    base = root / "captures" / str(n)
    seed = base / seed_name
    work = base / name
    work.mkdir(mode=0o700)
    os.chdir(work)
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    source = rows(n) if name == "Costs" else (HERE / "Uniqueness.lean").read_text()
    Path(name + ".lean").write_text(source)
    budget = Budget(start, (checker / "tools").read_text().strip(),
                    f"{seed}:{root / 'imports'}:{checker / 'modules'}")
    budget.phase(name, [name], emit=False)
    log = Path(name + ".log").read_text()
    chunks.audit(log, [])
    if packet.read_bytes() != data or (seed / packet).read_bytes() != data:
        raise ValueError("changed input")
    if name == "Costs":
        marks = [line.split() for line in Path("markers").read_text().splitlines()]
        if [key for key, _ in marks] != ["start", *TERMS]:
            raise ValueError("wrong phase list")
        for (_, before), (label, after) in zip(marks, marks[1:]):
            print("ROW_NS", n, label, int(after) - int(before))
    else:
        print(decoder_record(n, log))
    print("DIAG", n, name, f"{budget.elapsed():.6f}", budget.peak + monitor())
    budget.check()


if __name__ == "__main__":
    if sys.argv[4:] not in ([], ["unique-4"]):
        raise ValueError("unexpected source")
    execute(Path(sys.argv[1]).resolve(), int(sys.argv[2]), sys.argv[3],
            "unique-4" if sys.argv[4:] else "split-3")

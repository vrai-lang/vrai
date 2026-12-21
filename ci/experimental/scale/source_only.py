"""Isolated, non-issuing source timing, with one fresh 90 s / 7 GiB budget."""
import os
import sys
import time
from hashlib import sha256
from pathlib import Path

import chunks
from bench import captures
from process_budget import Budget, Deadline, monitor


def measure(root: Path, n: int) -> None:
    start = time.monotonic()
    data = captures(root)[n]
    checker = root / "build/install/checker"
    wd = root / "captures" / str(n) / "source-only"
    source = Path(__file__).with_name("SourceOnly.lean").read_bytes()
    wd.mkdir(mode=0o700)
    os.chdir(wd)
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    path = Path("SourceOnly.lean")
    path.write_bytes(source)
    budget = Budget(start, (checker / "tools").read_text().strip(),
                    f"{root / 'imports'}:{checker / 'modules'}")
    try:
        budget.phase("source-only", ["SourceOnly"], emit=False)
        budget.check()
        stopped = False
    except Deadline:
        stopped = True
    elapsed = budget.elapsed()
    if (packet.read_bytes() != data or (wd.parent / packet).read_bytes() != data
            or path.read_bytes() != source):
        raise ValueError("changed source diagnostic input")
    digest = sha256(data).hexdigest()
    begin = int(Path("source-start").read_text())
    peak = budget.peak + monitor()
    if peak > chunks.LIMIT_KIB:
        raise MemoryError("aggregate source diagnostic peak over budget")
    if stopped:
        print("SOURCE_ONLY", n, "TIMEOUT", digest, f"{elapsed:.6f}", peak)
        raise SystemExit(124)
    end = int(Path("source-end").read_text())
    seconds = (end - begin) / 1e9
    if not 0 < seconds <= elapsed:
        raise ValueError("invalid source markers")
    log = Path("SourceOnly.log").read_text()
    chunks.audit(log, ["subject", "independent"])
    budget.check()
    print(log.strip())
    print("SOURCE_ONLY", n, "FINISHED", digest, f"{elapsed:.6f}", peak, f"{seconds:.6f}")


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(), int(sys.argv[2]))

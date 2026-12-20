"""Stock Lean cover cost, never an issuance path."""
import json
import re
import subprocess
import sys
import time
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZES = [100, 625, 1000, 2500, 5000, 10000]


def run(root: Path, n: int, name: str, limit: float) -> str:
    checker = root / "build/install/checker"
    lean = (checker / "tools").read_text().strip()
    wd = root / "captures" / str(n)
    output = wd / (name + ".log")
    cmd = [lean, "-j1", "-s131072", "-M8192", "-DwarningAsError=true", str(HERE / (name + ".lean"))]
    start = time.monotonic()
    stopped = ""
    peak = 0
    with output.open("xb") as log:
        with subprocess.Popen(cmd, cwd=wd, stdout=log, stderr=subprocess.STDOUT,
                              env={"LEAN_PATH": str(checker / "modules")}) as proc:
            while proc.poll() is None:
                try:
                    status = Path(f"/proc/{proc.pid}/status").read_text()
                except FileNotFoundError:
                    break
                match = re.search(r"VmHWM:\s*(\d+)", status)
                if match:
                    peak = max(peak, int(match[1]))
                if peak > 7 * 1024**2 or time.monotonic() - start > limit:
                    stopped = "memory" if peak > 7 * 1024**2 else "timeout"
                    proc.kill()
                    break
                time.sleep(.02)
        elapsed = time.monotonic() - start
    detail = output.read_text(errors="replace")
    result = stopped or ("error" if proc.returncode else "complete")
    print(detail[-1800:].strip())
    print(f"BENCH {n} {name} {result} {elapsed:.3f} s {peak} KiB")
    return result


def main(root: Path) -> None:
    ids = set()
    failures = []
    for n in SIZES:
        path = root / "captures" / str(n) / "rust-run.json"
        data = path.read_bytes()
        packet = json.loads(data)
        nonce = packet["requested"]["run"]
        if (nonce in ids or packet["distinct"] != n or len(packet["cover"]) != n
                or packet["kind"] != "ok" or packet["exit"] != 0 or packet["cached"]):
            raise ValueError(f"invalid capture: {n}")
        ids.add(nonce)
        print("PACKET", n, len(data), sha256(data).hexdigest())
        if run(root, n, "Profile", 140) == "error":
            failures.append((n, "profile"))
        if n in (100, 625) and run(root, n, "Baseline", 90) == "error":
            failures.append((n, "kernel"))
        if path.read_bytes() != data:
            raise ValueError("packet changed during benchmark")
    if failures:
        raise ValueError(failures)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

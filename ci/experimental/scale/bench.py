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


def phase_costs(wd: Path, name: str, complete: bool) -> None:
    if name not in ("Profile", "KernelProfile"):
        return
    kernel = name == "KernelProfile"
    path = wd / ("kernel-phases" if kernel else "profile-phases")
    if not path.exists() and not complete:
        return
    previous = 0
    stages = []
    for line in path.read_text().splitlines():
        stage, value = line.split()
        stages.append(stage)
        ns = int(value)
        if kernel:
            if previous:
                print(f"PHASE kernel_{stage} {ns - previous}")
            previous = ns
        else:
            print(f"PHASE {stage} {ns}")
    if complete and kernel and stages != ["begin", "quote", "initial", "rows", "closure", "nodup"]:
        raise ValueError(f"missing kernel measurements: {stages}")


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
                              env={"LEAN_PATH": f"{root / 'imports'}:{checker / 'modules'}"}) as proc:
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
    phase_costs(wd, name, result == "complete")
    if result == "complete":
        if "sorryAx" in detail or "sorry" in detail:
            raise ValueError(f"unchecked proof at {name}")
        if name == "Baseline":
            reports = re.findall(r"'F0029.RustSearch.Scale.verified' depends on axioms: \[([^\]]+)\]", detail)
            if len(reports) != 1 or set(reports[0].split(", ")) - {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("missing or unexpected theorem audit")
        if name == "Missing" and "rejected missing reachable successor" not in detail:
            raise ValueError("wrong missing-row control")
    print(f"BENCH {n} {name} {result} {elapsed:.3f} s {peak} KiB")
    return result


def captures(root: Path) -> dict[int, bytes]:
    ids = set()
    inputs = {}
    collector = (root / "capture.log").read_text()
    for n in SIZES:
        path = root / "captures" / str(n) / "rust-run.json"
        data = path.read_bytes()
        packet = json.loads(data)
        nonce = packet["requested"]["run"]
        if (nonce in ids or packet["distinct"] != n or len(packet["cover"]) != n
                or packet["kind"] != "ok" or packet["exit"] != 0 or packet["cached"]):
            raise ValueError(f"invalid capture: {n}")
        ids.add(nonce)
        digest = sha256(data).hexdigest()
        if len(re.findall(rf"\bCAPTURE {n} \d+ {digest} {re.escape(nonce)}$", collector, re.M)) != 1:
            raise ValueError("packet differs from Rust capture")
        inputs[n] = data
    return inputs


def main(root: Path) -> None:
    failures = []
    for n, data in captures(root).items():
        path = root / "captures" / str(n) / "rust-run.json"
        print("PACKET", n, len(data), sha256(data).hexdigest())
        if run(root, n, "Startup", 30) != "complete":
            raise ValueError("import failed")
        if n == 100 and run(root, n, "Missing", 60) != "complete":
            failures.append((n, "missing-row control"))
        if run(root, n, "Profile", 140) == "error":
            failures.append((n, "profile"))
        status = run(root, n, "Baseline", 90)
        if status == "error" or (n == 100 and status != "complete"):
            failures.append((n, "kernel"))
        if n in (100, 625):
            status = run(root, n, "KernelProfile", 90)
            if status == "error" or (n == 100 and status != "complete"):
                failures.append((n, "kernel components"))
        if path.read_bytes() != data:
            raise ValueError("packet changed during benchmark")
    if failures:
        raise ValueError(failures)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

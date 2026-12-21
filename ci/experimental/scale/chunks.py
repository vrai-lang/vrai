"""One fresh stock kernel process per measurement. Only full proves safety."""
import re
import resource
import signal
import subprocess
import sys
import time
from hashlib import sha256
from pathlib import Path

from bench import captures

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


def declaration(n: int, full: bool) -> tuple[str, list[str]]:
    parts = [f"part{i}" for i in range((n + WIDTH - 1) // WIDTH)]
    lines = packet() + [block(i, full) for i in range(len(parts))]
    reports = parts
    if full:
        lines.extend(assembly(parts))
        reports = ["covered", "verified"]
    return module(lines, reports), reports


def run(root: Path, n: int, mode: str) -> None:
    start = time.monotonic()
    if mode not in ("full", "local", "controls"):
        raise ValueError(mode)
    data = captures(root)[n]
    checker = root / "build/install/checker"
    wd = root / "captures" / str(n)
    if mode == "controls":
        source = (Path(__file__).resolve().parents[3] /
                  "formal/experimental/scale/PacketControls.lean").read_text()
        required = ["retained", "missingEdge", "missingTarget", "badIndex", "changedValue"]
    else:
        source, required = declaration(n, mode == "full")
    (wd / (mode + ".lean")).write_text(source)
    markers = wd / "markers"
    if markers.exists():
        raise ValueError("stale timing data")
    cmd = [(checker / "tools").read_text().strip(), f"-j{THREADS}", "-s131072",
           "-M7168", "-DwarningAsError=true", mode + ".lean"]
    output = wd / (mode + ".log")
    env = {"LEAN_PATH": f"{root / 'imports'}:{checker / 'modules'}"}
    reason = None
    with output.open("xb") as log:
        with subprocess.Popen(cmd, cwd=wd, stdout=log, stderr=subprocess.STDOUT, env=env) as proc:
            while proc.poll() is None:
                try:
                    status = Path(f"/proc/{proc.pid}/status").read_text()
                except FileNotFoundError:
                    break
                found = re.search(r"VmHWM:\s*(\d+)", status)
                if found:
                    reason = stop(int(found[1]), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                                  time.monotonic() - start)
                    if reason:
                        proc.kill()
                        break
                time.sleep(.01)
    # A fresh Python invocation launches exactly one child. Both Lean threads
    # share its address space. The sum of peak RSS values is conservative.
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = child.ru_maxrss
    cpu = child.ru_utime + child.ru_stime
    monitor = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    elapsed = time.monotonic() - start
    timed_kill = reason == "timeout" and proc.returncode == -signal.SIGKILL
    reason = stop(peak, monitor, elapsed) or reason
    detail = output.read_text(errors="replace")
    print(detail[-3200:].strip())
    if reason == "memory" or (proc.returncode and not timed_kill):
        raise ValueError(f"{n} {mode}: {reason or proc.returncode}, {elapsed:.3f} s, "
                         f"{peak + monitor} aggregate KiB")
    if (wd / "rust-run.json").read_bytes() != data:
        raise ValueError("packet changed during measurement")
    begin, ready = markers.read_text().splitlines()
    markers.rename(wd / (mode + ".markers"))
    quote = (int(ready.removeprefix("ready ")) - int(begin.removeprefix("begin "))) / 1e9
    print("PROCESS", n, mode, f"{cpu:.6f} CPU_s", f"{cpu / elapsed:.3f} CPU/wall")
    fields = (n, mode, sha256(data).hexdigest(), THREADS, WIDTH, f"{elapsed:.6f}",
              f"{quote:.6f}", peak, monitor, peak + monitor)
    if reason:
        print("CENSORED", reason, *fields)
        raise SystemExit(124)
    audit(detail, required)
    print("CHUNKS", *fields)


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3])

#!/usr/bin/env python3
"""Guarded stock-Lean checks on Linux, with the limits of the Mac host's lean_guard.py.

The F0029 driver and its build recipes run every Lean leaf through a guard and read the
guard's last stderr line. On the Mac host that guard is delivery-v2/lane_lean.py around
lean_guard.py (seatbelt, ps and sysctl sampling). GitHub-hosted runners are Linux, so this
script gives the same contract there:

  python3 -B ci/guard/linux_lean.py [--lean-path P] ~/.elan/toolchains/leanprover--lean4---v4.X.Y/bin/lean -j1 ... FILE.lean

Limits, all the Mac guard's values (see docs/research/f0029-differential.md, "Guards"):

* one stock elan Lean, single-threaded (`-j1` required, `--run` refused);
* RLIMIT_CPU 900 s, RLIMIT_CORE 0, RLIMIT_FSIZE 64 MiB;
* wall time 1,080 s;
* resident memory sampled every 50 ms from /proc: the Lean process tree below 16 GiB, and
  every Lean process of this user below the slot pool, with room for a full 16 GiB slot
  at admission; the final ru_maxrss below 16 GiB;
* memory pressure: no swap growth of 256 MiB or more over the baseline, and no sustained
  full-stall pressure (PSI `full avg10` above 10) where the kernel reports it;
* slots: one fcntl-locked slot per 16 GiB of physical memory, at least one;
* no network: Lean runs in a new user and network namespace, and the guard fails closed
  when the kernel refuses one.

The last stderr line is the Mac guard's status object (`exit`, `mode`, `wall`, `cpu`,
`peak_bytes` in bytes, `aggregate_sampled_peak`, `first`, `observed`, `last`,
`stop_reason`) plus `guard: "linux"`.
"""
from __future__ import annotations

import fcntl
import json
import os
import resource
import signal
import subprocess
import sys
import time
from pathlib import Path

MIB = 1 << 20
CAP = 16384 * MIB
CPU_SECONDS = 900
WALL_SECONDS = 1080
FILE_LIMIT = 64 * MIB
SWAP_GROWTH = 256 * MIB
PRESSURE_LIMIT = 10.0
WAIT_SECONDS = 1800
TOOLCHAINS = Path.home() / ".elan/toolchains"


def stock_lean(path: str) -> Path | None:
    resolved = Path(path).resolve()
    toolchain = resolved.parent.parent
    if (resolved.name == "lean" and resolved.parent.name == "bin" and toolchain.parent == TOOLCHAINS.resolve()
            and toolchain.name.startswith("leanprover--lean4---v4.")):
        return resolved
    return None


def meminfo() -> dict[str, int]:
    out = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, rest = line.split(":", 1)
        out[key] = int(rest.split()[0]) * 1024
    return out


def pressure() -> float:
    try:
        for line in Path("/proc/pressure/memory").read_text().splitlines():
            if line.startswith("full "):
                return float(dict(kv.split("=") for kv in line.split()[1:])["avg10"])
    except OSError:
        pass
    return 0.0


def processes() -> list[tuple[int, int, str, int]]:
    """(pid, parent, command, rss bytes) of this user's processes."""
    rows = []
    uid = os.getuid()
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            if entry.stat().st_uid != uid:
                continue
            fields = {}
            for line in (entry / "status").read_text().splitlines():
                key, _, value = line.partition(":")
                fields[key] = value.strip()
        except OSError:
            continue
        rss = int(fields.get("VmRSS", "0 kB").split()[0]) * 1024
        rows.append((int(entry.name), int(fields.get("PPid", "0")), fields.get("Name", ""), rss))
    return rows


def sample(pid: int) -> tuple[float, int, int, int]:
    """(pressure, swap used, every Lean of this user, the guarded process tree), in bytes."""
    info = meminfo()
    swap = info.get("SwapTotal", 0) - info.get("SwapFree", 0)
    rows = processes()
    tree, frontier = set(), {pid} if pid > 0 else set()
    while frontier:
        tree |= frontier
        frontier = {p for p, parent, _, _ in rows if parent in frontier} - tree
    own = sum(rss for p, _, _, rss in rows if p in tree) if pid > 0 else 0
    total = sum(rss for p, _, name, rss in rows if name in ("lean", "lake", "leanc") or p in tree)
    return pressure(), swap, total, own


def slots() -> int:
    return max(1, meminfo()["MemTotal"] // CAP)


def check(state: tuple[float, int, int, int], base: int, pool: int, admission: bool) -> None:
    stall, swap, total, own = state
    if stall > PRESSURE_LIMIT or swap - base >= SWAP_GROWTH:
        raise RuntimeError(f"pressure or swap growth {state} baseline {base}")
    if own >= CAP or total >= pool or (admission and total + CAP > pool):
        raise RuntimeError(f"RSS limit {state}")


def reserve(count: int):
    directory = Path(os.environ.get("XDG_RUNTIME_DIR") or f"/tmp/vrai-lean-guard-{os.getuid()}")
    directory.mkdir(mode=0o700, exist_ok=True)
    if directory.is_symlink() or directory.stat().st_uid != os.getuid() or directory.stat().st_mode & 0o077:
        raise RuntimeError("unsafe slot directory")
    deadline = time.monotonic() + WAIT_SECONDS
    while True:
        for index in range(count):
            lock = (directory / f"vrai-lean-slot-{index}").open("a+b")
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return lock
            except BlockingIOError:
                lock.close()
        if time.monotonic() >= deadline:
            raise RuntimeError(f"all {count} slots are occupied")
        time.sleep(0.2)


def confine() -> None:
    """In the child, before exec: limits, then a private network namespace."""
    for kind, value in ((resource.RLIMIT_CPU, CPU_SECONDS), (resource.RLIMIT_CORE, 0),
                        (resource.RLIMIT_FSIZE, FILE_LIMIT)):
        resource.setrlimit(kind, (value, value))
    unshare(CLONE_NEWUSER | CLONE_NEWNET)


CLONE_NEWUSER, CLONE_NEWNET = 0x10000000, 0x40000000


def unshare(flags: int) -> None:
    """os.unshare from Python 3.12, or libc's for older interpreters."""
    if hasattr(os, "unshare"):
        os.unshare(flags)
        return
    import ctypes
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.unshare(flags) != 0:
        errno = ctypes.get_errno()
        raise OSError(errno, os.strerror(errno))


def parse(argv: list[str]) -> list[str]:
    if argv[:1] == ["--lean-path"]:
        if len(argv) < 3:
            raise ValueError("--lean-path needs a value and a check")
        os.environ["LEAN_PATH"] = argv[1]
        argv = argv[2:]
    if not argv or stock_lean(argv[0]) is None:
        raise ValueError("give a stock elan toolchain's bin/lean")
    if "-j1" not in argv or "--run" in argv:
        raise ValueError("single-threaded direct Lean checks only")
    return [str(stock_lean(argv[0])), *argv[1:]]


def run(args: list[str]) -> int:
    if not sys.platform.startswith("linux"):
        raise RuntimeError("this guard is the Linux one; use delivery-v2/lane_lean.py on the Mac host")
    cancelled: list[int] = []
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, lambda signum, frame: cancelled.append(signum))
    count = slots()
    pool = count * CAP
    with reserve(count):
        first = sample(-1)
        check(first, first[1], pool, True)
        if cancelled:
            raise RuntimeError("cancelled before launch")
        start = time.monotonic()
        proc = subprocess.Popen(args, preexec_fn=confine)
        peak, state, failure, last, usage = first[2], first, None, None, None
        try:
            while True:
                if cancelled:
                    raise RuntimeError("cancelled")
                pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                if pid:
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    break
                state = sample(proc.pid)
                peak = max(peak, state[2])
                check(state, first[1], pool, False)
                if time.monotonic() - start >= WALL_SECONDS:
                    raise RuntimeError("wall time")
                time.sleep(0.05)
        except Exception as exc:
            failure = exc
        finally:
            if proc.returncode is None:
                try:
                    os.kill(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                _, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - start
        cpu = usage.ru_utime + usage.ru_stime
        peak_bytes = usage.ru_maxrss * 1024  # Linux reports KiB
        try:
            last = sample(-1)
            peak = max(peak, last[2])
            check(last, first[1], pool, False)
            if elapsed >= WALL_SECONDS:
                failure = failure or RuntimeError("wall time")
            if proc.returncode == -signal.SIGXCPU or cpu >= CPU_SECONDS:
                failure = failure or RuntimeError("cpu time")
            if not 0 < peak_bytes < CAP:
                raise RuntimeError("resource limit")
        except Exception as exc:
            failure = failure or exc
    if cancelled:
        failure = failure or RuntimeError("cancelled")
    print(json.dumps(dict(exit=proc.returncode, mode="direct", wall=elapsed, cpu=cpu, peak_bytes=peak_bytes,
                          aggregate_sampled_peak=peak, first=first, observed=state, last=last,
                          stop_reason=str(failure) if failure else None, guard="linux")), file=sys.stderr)
    if failure is not None:
        raise failure
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode


def main(argv: list[str]) -> int:
    return run(parse(argv))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

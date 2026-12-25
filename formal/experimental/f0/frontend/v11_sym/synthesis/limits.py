"""The limits of one model, and what is left of them.

One `Budget` counts the CPU time of this process and of every process below it, and the most memory that one of them
had. A process that would pass a limit is killed, so a limit is the end of the attempt and never a slower one.
"""
import os
import resource
import signal
import subprocess
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path

ROUNDS = 32
CLAUSES = 128
DISCOVERY_CPU = 300.0  # seconds
REPLAY_CPU = 1200.0  # seconds, for the final certificate, its check and its audit
MEMORY = 2000.0  # MB for each process
UNIT = 1 << 20 if sys.platform == "darwin" else 1 << 10  # of ru_maxrss


class Exhausted(Exception):
    """A limit was reached. The model stays open."""


@dataclass(frozen=True)
class Done:
    code: int
    said: str
    cpu: float
    peak: float
    killed: str | None  # the limit that ended it


def spent_here() -> float:
    use = resource.getrusage(resource.RUSAGE_SELF)
    return use.ru_utime + use.ru_stime


def below(pid: int) -> list[tuple[int, float, float]]:
    """Every process below this one that runs now, with its CPU seconds and memory in MB."""
    table = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss=,time="], capture_output=True, text=True).stdout
    rows: dict[int, tuple[int, float, float]] = {}
    for line in table.splitlines():
        p, parent, rss, clock = line.split()
        days, _, rest = clock.rpartition("-")
        seconds = 0.0
        for part in rest.split(":"):
            seconds = seconds * 60 + float(part)
        rows[int(p)] = (int(parent), seconds + 86400 * int(days or 0), int(rss) / 1024)
    found, todo = [], [pid]
    while todo:
        at = todo.pop()
        for p, (parent, cpu, rss) in rows.items():
            if parent == at:
                found.append((p, cpu, rss))
                todo.append(p)
    return found


class Budget:
    """CPU seconds and memory of one phase of one model."""

    def __init__(self, cpu: float, memory: float = MEMORY) -> None:
        self.limit, self.memory = cpu, memory
        self.children, self.peak = 0.0, 0.0
        self.start = spent_here()

    @property
    def cpu(self) -> float:
        return self.children + spent_here() - self.start

    @property
    def left(self) -> float:
        return self.limit - self.cpu

    def check(self) -> None:
        if self.left <= 0:
            raise Exhausted(f"{self.limit:.0f} CPU s")

    def run(self, command: list[object], cwd: Path, most: float | None = None) -> Done:
        """Run one program, for at most `most` CPU seconds and never past the budget."""
        self.check()
        seconds = self.left if most is None else min(most, self.left)
        out = cwd / "said.log"
        with out.open("wb") as log:
            process = subprocess.Popen([str(x) for x in command], cwd=cwd, stdout=log, stderr=subprocess.STDOUT)
            killed: list[str] = []
            stop = threading.Event()

            def watch() -> None:
                while not stop.wait(0.2):
                    row = subprocess.run(["ps", "-o", "rss=,time=", "-p", str(process.pid)], capture_output=True, text=True)
                    if not row.stdout.strip():
                        continue
                    rss, clock = row.stdout.split()
                    used = 0.0
                    for part in clock.split("-")[-1].split(":"):
                        used = used * 60 + float(part)
                    why = "memory" if int(rss) / 1024 > self.memory else "cpu" if used > seconds else None
                    if why:
                        killed.append(why)
                        process.kill()
                        return

            guard = threading.Thread(target=watch, daemon=True)
            guard.start()
            _, status, use = os.wait4(process.pid, 0)
            stop.set()
            guard.join()
            process.returncode = os.waitstatus_to_exitcode(status)
        cpu, peak = use.ru_utime + use.ru_stime, use.ru_maxrss / UNIT
        self.children += cpu
        self.peak = max(self.peak, peak)
        return Done(process.returncode, out.read_text(errors="replace"), cpu, peak, killed[0] if killed else None)


class Watch:
    """Holds whatever runs below this process to a budget, for code that starts its own processes."""

    def __init__(self, cpu: float, memory: float = MEMORY) -> None:
        self.limit, self.memory = cpu, memory
        self.killed: str | None = None
        self.stop = threading.Event()
        self.base = self.ended()
        self.thread = threading.Thread(target=self.watch, daemon=True)

    @staticmethod
    def ended() -> float:
        use = resource.getrusage(resource.RUSAGE_CHILDREN)
        return use.ru_utime + use.ru_stime

    def watch(self) -> None:
        own = os.getpid()
        while not self.stop.wait(0.5):
            running = [x for x in below(own) if x[1] > 0 or x[2] > 0]
            used = self.ended() - self.base + sum(cpu for _, cpu, _ in running)
            why = ("memory" if any(rss > self.memory for *_, rss in running) else "cpu" if used > self.limit else None)
            if why:
                self.killed = self.killed or why
                for pid, *_ in running:
                    try:
                        os.kill(pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass

    def __enter__(self) -> "Watch":
        self.thread.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.stop.set()
        self.thread.join()


def now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

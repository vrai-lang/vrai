"""Measure and limit all stock Lean processes in a fresh verification."""
import os
import re
import resource
import signal
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

import chunk_plan as chunks


class Deadline(Exception):
    """The common 90 s proof budget elapsed."""


def monitor() -> int:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def limit(peaks: list[int], monitor_peak: int, elapsed: float) -> str | None:
    return chunks.stop(sum(peaks), monitor_peak, elapsed)


@dataclass
class Budget:
    start: float
    lean: str
    search: str
    cpu: float = 0
    peak: int = 0
    stages: dict[str, float] = field(default_factory=dict)

    def elapsed(self) -> float:
        return time.monotonic() - self.start

    def check(self) -> None:
        reason = limit([self.peak], monitor(), self.elapsed())
        if reason == 'memory':
            raise MemoryError(f"aggregate peak {self.peak + monitor()} KiB")
        if reason:
            raise Deadline("invocation deadline")

    def phase(self, label: str, names: list[str], emit: bool = True) -> None:
        self.tracks(label, [[name] for name in names], {}, emit=emit)

    def tracks(self, label: str, lanes: list[list[str]], imports: dict[str, list[str]],
               *, emit: bool = True, before: Callable[[], None] | None = None,
               after: Callable[[str], None] | None = None) -> None:
        """At most one direct Lean child per lane. Only an audited exit
        releases dependents. Keep the sum of lane maxima through teardown,
        including siblings that have already finished.
        """
        begin = self.elapsed()
        start_cpu = self.cpu
        self.check()
        names = sum(lanes, [])
        pending = set(names)
        if not pending or len(pending) != len(names):
            raise ValueError("empty or repeated worker")
        todo = [list(reversed(lane)) for lane in lanes]
        running: dict[int, tuple[int, str, float]] = {}
        peaks = [0] * len(lanes)
        try:
            while pending:
                busy = {lane for lane, _, _ in running.values()}
                for lane, queue in enumerate(todo):
                    if lane in busy or not queue:
                        continue
                    name = queue[-1]
                    if pending.intersection(imports.get(name, [])):
                        continue
                    if before:
                        before()
                    self.check()
                    queue.pop()
                    args = [self.lean, "-j1", "-s131072", "-M7168", "-DwarningAsError=true"]
                    if emit:
                        args.extend(["-o", name + ".olean"])
                    args.append(name + ".lean")
                    actions = [(os.POSIX_SPAWN_OPEN, 1, name + ".log",
                                os.O_WRONLY | os.O_EXCL | os.O_CREAT, 0o600),
                               (os.POSIX_SPAWN_DUP2, 1, 2)]
                    started = self.elapsed()
                    pid = os.posix_spawn(self.lean, args, {"LEAN_PATH": self.search},
                                         file_actions=actions)
                    running[pid] = (lane, name, started)
                    print("START_WORKER", name, f"{started:.6f}", lane)
                if not running:
                    raise ValueError(f"blocked proof modules: {sorted(pending)}")
                finished = []
                for pid, (lane, name, started) in list(running.items()):
                    done, status, ru = os.wait4(pid, os.WNOHANG)
                    if done:
                        del running[pid]
                        peaks[lane] = max(peaks[lane], ru.ru_maxrss)
                        self.cpu += ru.ru_utime + ru.ru_stime
                        print("WORKER", name, f"{self.elapsed() - started:.6f}", ru.ru_maxrss)
                        if status:
                            print(Path(name + ".log").read_text(errors="replace")[:2000])
                            raise ValueError(f"{name} exit {os.waitstatus_to_exitcode(status)}")
                        finished.append(name)
                    else:
                        try:
                            data = Path(f"/proc/{pid}/status").read_text()
                        except (FileNotFoundError, ProcessLookupError):
                            continue
                        rss = re.search(r"VmHWM:\s*(\d+)", data)
                        if rss:
                            peaks[lane] = max(peaks[lane], int(rss[1]))
                self.peak = max(self.peak, sum(peaks))
                self.check()
                for name in finished:
                    if after:
                        after(name)
                    pending.remove(name)
                if not finished:
                    time.sleep(.01)
        finally:
            # Include even the last sibling's RSS and teardown in a stop.
            for pid in running:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            failures = []
            for pid, (lane, name, started) in running.items():
                _, status, ru = os.wait4(pid, 0)
                self.cpu += ru.ru_utime + ru.ru_stime
                peaks[lane] = max(peaks[lane], ru.ru_maxrss)
                print("STOP_WORKER", name, f"{self.elapsed() - started:.6f}", ru.ru_maxrss)
                if os.waitstatus_to_exitcode(status) not in (0, -signal.SIGKILL):
                    failures.append(name)
            self.peak = max(self.peak, sum(peaks))
            self.stages[label] = self.elapsed() - begin
            print("BATCH", label, len(lanes), f"{self.stages[label]:.6f}",
                  f"{self.cpu - start_cpu:.6f}", *peaks)
            if failures:
                raise ValueError(f"modules failed during teardown: {failures}")
            if self.peak + monitor() > chunks.LIMIT_KIB:
                raise MemoryError("aggregate RSS over budget")

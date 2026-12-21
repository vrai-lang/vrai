"""Measure and limit all stock Lean processes in a fresh verification."""
import os
import re
import resource
import signal
import time
from dataclasses import dataclass, field
from pathlib import Path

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
        """Conservatively retain the sum of each sibling's high-water mark.

        Children are direct, single-threaded Lean invocations. There is no
        shell, Lake job, subprocess tree or cross-attempt object directory.
        """
        begin = self.elapsed()
        start_cpu = self.cpu
        self.check()
        running: dict[int, str] = {}
        peaks = dict.fromkeys(names, 0)
        try:
            for name in names:
                args = [self.lean, "-j1", "-s131072", "-M7168", "-DwarningAsError=true"]
                if emit:
                    args.extend(["-o", name + ".olean"])
                args.append(name + ".lean")
                actions = [(os.POSIX_SPAWN_OPEN, 1, name + ".log",
                            os.O_WRONLY | os.O_EXCL | os.O_CREAT, 0o600),
                           (os.POSIX_SPAWN_DUP2, 1, 2)]
                pid = os.posix_spawn(self.lean, args, {"LEAN_PATH": self.search},
                                     file_actions=actions)
                running[pid] = name
            while running:
                for pid, name in list(running.items()):
                    done, status, ru = os.wait4(pid, os.WNOHANG)
                    if done:
                        del running[pid]
                        peaks[name] = max(peaks[name], ru.ru_maxrss)
                        self.cpu += ru.ru_utime + ru.ru_stime
                        print("WORKER", name, f"{self.elapsed() - begin:.6f}", peaks[name])
                        if status:
                            print(Path(name + ".log").read_text(errors="replace")[:2000])
                            raise ValueError(f"{name} exit {os.waitstatus_to_exitcode(status)}")
                    else:
                        try:
                            data = Path(f"/proc/{pid}/status").read_text()
                        except FileNotFoundError:
                            continue
                        rss = re.search(r"VmHWM:\s*(\d+)", data)
                        if rss:
                            peaks[name] = max(peaks[name], int(rss[1]))
                self.peak = max(self.peak, sum(peaks.values()))
                self.check()
                if running:
                    time.sleep(.01)
        finally:
            # Include even the last sibling's RSS and teardown in a stop.
            for pid in running:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            failures = []
            for pid, name in running.items():
                _, status, ru = os.wait4(pid, 0)
                self.cpu += ru.ru_utime + ru.ru_stime
                peaks[name] = max(peaks[name], ru.ru_maxrss)
                if os.waitstatus_to_exitcode(status) not in (0, -signal.SIGKILL):
                    failures.append(name)
            self.peak = max(self.peak, sum(peaks.values()))
            self.stages[label] = self.elapsed() - begin
            print("BATCH", label, len(names), f"{self.stages[label]:.6f}",
                  f"{self.cpu - start_cpu:.6f}", *peaks.values())
            if failures:
                raise ValueError(f"modules failed during teardown: {failures}")
            if self.peak + monitor() > chunks.LIMIT_KIB:
                raise MemoryError("aggregate RSS over budget")

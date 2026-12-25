"""Which files did the processes of a job open? Read from a log of strace.

A guard inside a program sees only that program. The kernel sees every process, the native ones too. What may be opened is
listed, and anything else is refused, whoever asked. A log that does not follow every process to its end is refused as well.
"""
import os
import re
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

# How a process gets at a file, or gives it another name. The question mark is for calls that a machine does not have.
CALLS = ("openat", "openat2", "open_by_handle_at", "execve", "execveat", "renameat2", "linkat", "symlinkat", "chdir", "fchdir",
         "connect", "io_uring_setup", "?open", "?creat", "?rename", "?renameat", "?link", "?symlink")
NAMES = ("rename", "renameat", "renameat2", "link", "linkat", "symlink", "symlinkat")
# Whoever uses these can read without a call that the log shows, so nobody may.
BLIND = ("open_by_handle_at", "io_uring_setup", "connect", "fchdir")
# How `open` says that it writes, makes or changes a file. `openat2` has the same words.
CHANGES = re.compile(r"\bO_(?:WRONLY|RDWR|ACCMODE|CREAT|TRUNC|APPEND|TMPFILE)\b")
SYSTEM = ("/usr/", "/lib/", "/lib64/", "/bin/", "/sbin/", "/etc/", "/proc/", "/sys/")
DEVICES = ("/dev/null", "/dev/zero", "/dev/urandom", "/dev/random", "/dev/tty")
LINE = re.compile(r"(\d+) +(.*)")
CALL = re.compile(r"(\w+)\((.*)\)\s+= (-?\d+|\?)(?:<(.*)>)?.*", re.S)
TEXT = r'"((?:[^"\\]|\\.)*)"(\.\.\.)?'
AT = re.compile(rf"(?:(?:AT_FDCWD|\d+)(?:<([^>]*)>)?,\s*)?{TEXT}")


class Refused(Exception):
    """The log shows something that may not be, or does not show everything."""


@dataclass(frozen=True)
class Rules:
    """What the processes may do. `own` is where they may write and give names, and `reads` says what else they may open."""
    own: Path
    reads: Callable[[str], bool]
    goes: Callable[[str], bool] = lambda path: False  # where else they may work
    writes: Callable[[str], bool] = lambda path: False  # what else they may write

    def may_open(self, path: str) -> bool:
        return within(path, self.own) or path.startswith(SYSTEM) or path in DEVICES or self.reads(path)

    def may_write(self, path: str) -> bool:
        """Whatever is written elsewhere could be read by a later request."""
        return within(path, self.own) or path in DEVICES or self.writes(path)


def within(path: str, place: Path) -> bool:
    return path == str(place) or path.startswith(f"{place}/")


def plain(name: str) -> bool:
    return "/" not in name and name not in ("", ".", "..")


def traced(log: Path, command: list[object], cwd: Path, env: dict[str, str], said: Path, seconds: float) -> int:
    """Run a command under strace. Gives its exit code. A strace that cannot work is an error and no exit code."""
    # Lean brings libuv, which asks every time for an io_uring and can do without. So the kernel seems not to have it.
    whole = ["strace", "-f", "-q", "-y", "--seccomp-bpf", "-s", "4096", "-e", f"trace={','.join(CALLS)}",
             "-e", "inject=io_uring_setup:error=ENOSYS", "-o", log, *command]
    try:
        with said.open("wb") as out:
            code = subprocess.run([str(x) for x in whole], cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out,
                                  stderr=subprocess.STDOUT, timeout=seconds).returncode
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Refused(f"strace did not run to its end: {type(e).__name__}") from e
    with said.open(errors="replace") as lines:
        for line in lines:
            if line.startswith("strace: "):
                raise Refused(f"strace says: {line.strip()[:200]}")
    return code


def judge(call: str, rules: Rules, seen: set[str]) -> None:
    """One finished call. One that failed opened nothing."""
    found = CALL.fullmatch(call)
    if found is None:
        raise Refused(f"a line of the log cannot be read: {call[:200]}")
    name, given, result, path = found.groups()
    if name == "connect" and "= -1 EINPROGRESS" in call:
        raise Refused(f"{name}: {call[:200]}")
    if not result.isdigit():
        return
    if name in BLIND:
        raise Refused(f"{name}, after which the log does not show what is read: {call[:200]}")
    if name in ("open", "openat", "openat2", "creat"):
        if path is not None and path.startswith("pipe:["):
            return  # /dev/fd/N of a pipe without a name, which only these processes have
        if path is None or not path.startswith("/"):
            raise Refused(f"a file without a path: {call[:200]}")
        seen.add(path)
        flags = given.rsplit('"', 1)[-1]  # behind the name, which can have any word in it
        if (name == "creat" or CHANGES.search(flags) or "O_RDONLY" not in flags) and not rules.may_write(path):
            raise Refused(f"wrote {path}")
        # The names in a directory are no secret, and Python looks for its modules that way.
        if "O_DIRECTORY" not in flags and not rules.may_open(path):
            raise Refused(f"opened {path}")
        return
    paths = AT.findall(given)[:2 if name in NAMES else 1]  # behind the program of `execve` are its arguments
    # Lean makes a file under another name in the same directory. Two plain names bring nothing in from elsewhere.
    if name == "rename" and len(paths) == 2 and all(plain(text) and not cut for _, text, cut in paths):
        return
    if len(paths) < (2 if name in NAMES else 1):
        raise Refused(f"{name} of a path that is not known: {call[:200]}")
    for base, text, cut in paths:
        where = os.path.normpath(os.path.join(base, text))
        # The log does not say where a process works, so a path from there could be any file.
        if cut or not where.startswith("/"):
            raise Refused(f"{name} of a path that is not known: {call[:200]}")
        if name in ("execve", "execveat") and not rules.may_open(where):
            raise Refused(f"ran {where}")
        if name in NAMES and not within(where, rules.own):
            raise Refused(f"{name} of {where}")
        if name == "chdir" and not within(where, rules.own) and not rules.goes(where):
            raise Refused(f"went to {where}")


def check(log: Path, rules: Rules, must: list[Path]) -> None:
    """Refuse a log with anything that the rules do not have. It must show that `must` was opened: a log that does not even
    show what is certainly read says nothing about the rest."""
    if not log.is_file():
        raise Refused("strace left no log")
    live: set[str] = set()
    begun: dict[str, str] = {}
    seen: set[str] = set()
    first, last = None, ("", "")
    with log.open(errors="surrogateescape") as lines:
        for line in lines:
            found = LINE.fullmatch(line.removesuffix("\n"))
            if found is None or not line.endswith("\n"):
                raise Refused(f"a line of the log cannot be read: {line[:200]!r}")
            pid, text = found.groups()
            first = first or pid
            last = pid, text
            if text.startswith("+++ "):
                live.discard(pid)
                begun.pop(pid, None)
                continue
            live.add(pid)
            if text.startswith("--- "):
                continue
            if text.endswith("<unfinished ...>"):
                begun[pid] = text.removesuffix("<unfinished ...>")
                continue
            if resumed := re.match(r"<\.\.\. \w+ resumed>", text):
                if pid not in begun:
                    raise Refused(f"the end of a call without its begin: {text[:200]}")
                text = begun.pop(pid) + text[resumed.end():]
            judge(text, rules, seen)
    if live or begun:
        raise Refused(f"the log ends before {len(live)} of the processes")
    if last != (first, "+++ exited with 0 +++"):
        raise Refused("the log does not end with the end of the first process")
    if missing := [str(x) for x in must if str(x) not in seen]:
        raise Refused(f"the log does not show that {missing[0]} was opened")

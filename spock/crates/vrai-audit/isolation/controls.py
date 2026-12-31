"""Trusted fixtures only. A proposal can never authorize its own use."""
import os
from pathlib import Path
import signal
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contract import Incomplete, Rejected, OBJECT, collect, digest, require
from runner import GUEST_ERRORS, REFUSALS, Result, approved, exercise, phase_run
from runtime import ROOT, checked


def exact(label, expected, fn):
    try:
        outcome = fn()
    except (Incomplete, Rejected) as exc:
        outcome = Result(2 if isinstance(exc, Incomplete) else 1, str(exc))
    if not isinstance(outcome, Result) or (outcome.code, outcome.reason) != expected:
        raise Incomplete("wrong control result")
    print(label, *expected, "observed")


def handoff_controls():
    for name, reason in (("plugin.so", "plugin"), ("Init.olean", "shadow module"),
                         ("extra", "extra output"), ("symlink", "symbolic link"),
                         ("hardlink", "hard link")):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            out = root / "output"
            out.mkdir()
            original = root / "fixture"
            original.write_bytes(b"trusted marker")
            leaf = out / OBJECT
            if name == "symlink":
                leaf.symlink_to(original)
            elif name == "hardlink":
                os.link(original, leaf)
            else:
                leaf.write_bytes(b"trusted marker")
                (out / name).touch()
            exact(name, (1, reason), lambda: collect(out))


def clean_revision(expected):
    def git(*args):
        return checked(["git", "--no-replace-objects", "-C", str(ROOT), *args]).decode().strip()
    head = git("rev-parse", "--verify", "HEAD")
    require(len(head) == 40 and head == expected and not git("status", "--porcelain"), "checkout")
    return head, git("rev-parse", "HEAD^{tree}")


def controls(path, pin, revision):
    raw = path.read_bytes()
    manifest = approved(raw, pin)
    start = clean_revision(revision)
    print("trusted checkout", *start, "reviewed inventory", digest(raw))
    exact("substituted inventory", (2, "pin mismatch"), lambda: approved(raw + b" ", pin))
    handoff_controls()
    result = exercise(raw, pin)
    if result.code:
        return result
    for phase, reason in REFUSALS.items():
        # Infrastructure exceptions, including cleanup errors, must never satisfy a control.
        observed = phase_run(phase, manifest)
        exact(phase, (2, reason), lambda: observed)
        print("expected resource refusal confirmed", phase)
    require(clean_revision(revision) == start, "checkout drift")
    return Result(0, "trusted controls only")


def expire(*_):
    raise Incomplete("aggregate deadline")


def diagnostic(exc):
    allowed = GUEST_ERRORS | {
        "pin mismatch", "runtime identity", "runtime closure", "checkout", "checkout drift",
        "wrong control result", "shared namespace", "record binding", "record shape", "record version",
        "cleanup failed", "container startup", "container status", "supervisor deadline",
        "unexpected stderr", "guest incomplete", "aggregate deadline", "missing build",
        "Docker image identity", "cgroup v2 required", "unidentified cgroup", "missing leader",
        "output quota", "invalid JSON", "attach mismatch", "container ID", "result frame",
        "missing controls", "different object", "object changed", "handoff mutation",
        "missing builder handoff", "mount path", "non-root required", "frame size", "frame",
        "bad base64", "duplicate key", "nonfinite number", "incomplete positive control",
    }
    if isinstance(exc, Incomplete) and str(exc) in allowed:
        return str(exc)
    return "unclassified failure"


def main():
    try:
        os.umask(0o077)
        signal.signal(signal.SIGALRM, expire)
        signal.signal(signal.SIGTERM, expire)
        signal.alarm(2400)
        path, = sys.argv[1:]
        result = controls(Path(path), os.getenv("REVIEWED_RUNTIME_SHA256"), os.getenv("GITHUB_SHA"))
        print(result.reason)
        return result.code
    except Rejected:
        print("rejected fixture")
        return 1
    except Exception as exc:
        # Only fixed diagnostics. Never print container, Git or exception text.
        if isinstance(exc, Incomplete) and str(exc) == "missing reviewed pin":
            print("incomplete, runtime proposal requires independent review")
        else:
            print("incomplete", diagnostic(exc))
        return 2
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    sys.exit(main())

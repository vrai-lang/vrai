"""Experimental setting.assumptions pair. The negative proves only a precondition.

The runner supplies the source SHA independently of any packet (also on synced
workers without Git metadata). Verification always runs both checkers again.
"""
import argparse
from contextlib import redirect_stdout
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
CLAIM = ROOT / "formal/experimental/f0/frontend/v11/controls/stateful_assumption_claim"
sys.path[:0] = [str(CLAIM), str(ROOT / "ci/language_coverage"), str(ROOT)]
import driver
from driver import decode, encode, require
from cases import BIN, DUMPS
from expansion import SOURCES
from run import digest

ENTRY = "ci/language_pairs/last/assumptions.spock"
OK, BAD = "admitted_ok", "admitted_bad"


def git(root: Path, *args: str, data: bytes | None = None) -> str:
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=root, input=data).decode().strip()


def clean_head(root: Path, revision: str) -> str:
    require(re.fullmatch("[0-9a-f]{40}", revision) and revision != "0" * 40, "expected full revision")
    require(git(root, "rev-parse", "--verify", "HEAD") == revision, "wrong checkout revision")
    require(not git(root, "status", "--porcelain"), "dirty checkout")
    return git(root, "rev-parse", "--verify", "HEAD^{tree}")


def prepare(root: Path, destination: Path, revision: str, commit: str) -> Path:
    """Restore an indexed archive in scratch space without changing its refs or worktree."""
    probe = subprocess.run(["git", "--no-replace-objects", "rev-parse", "--verify", "-q", "HEAD"],
                           cwd=root, capture_output=True)
    if probe.returncode == 0:
        clean_head(root, revision)
        return root
    if probe.returncode != 1 or probe.stderr or probe.stdout:
        probe.check_returncode()
    require(git(root, "symbolic-ref", "HEAD").startswith("refs/heads/") and not git(root, "for-each-ref"),
            "expected an unborn archive with no refs")
    require(commit and not git(root, "ls-files", "--others", "--exclude-standard"), "unbound archive")
    git(root, "diff", "--quiet", "--no-ext-diff", "--")
    tree = git(root, "write-tree")
    raw = bytes.fromhex(commit)
    require(raw.startswith(f"tree {tree}\n".encode()), "wrong archive tree")

    # ci/test_fragment.py also reads HEAD, with its own environment. Give all
    # consumers an ordinary detached checkout of the exact original commit.
    destination.mkdir()
    git(root, "checkout-index", "--all", f"--prefix={destination.resolve()}/")
    git(destination, "init", "--quiet")
    git(destination, "add", "--force", "--all")
    require(git(destination, "write-tree") == tree, "changed archive contents")
    restored = git(destination, "hash-object", "-t", "commit", "-w", "--stdin", data=raw)
    require(restored == revision, "wrong archive revision")
    git(destination, "update-ref", "--no-deref", "HEAD", restored)
    clean_head(destination, revision)
    return destination


def checkout(revision: str) -> str:
    tree = clean_head(ROOT, revision)
    require(digest(ENTRY) == SOURCES[ENTRY], "changed fixture")
    return tree


def tools() -> dict:
    here = Path(__file__).resolve().parent.relative_to(ROOT)
    paths = [BIN, DUMPS[1], driver.OBSERVER.relative_to(ROOT), CLAIM.relative_to(ROOT) / "driver.py",
             "ci/language_pairs/stateful_assumptions/check.py", here / "collect.py", here / "justfile",
             here / "test_collect.py", "ci/test_fragment.py"]
    return {str(path): digest(path) for path in paths} | {"lean": digest(driver.cli.compiler())}


def observations() -> dict:
    # The corpus judge requires assertions. Keep that dependency isolated even
    # when the receipt driver and the packet verifier run under -OO.
    from ci.language_pairs.stateful_assumptions import check

    cases = {}
    with TemporaryDirectory() as tmp:
        for case in (check.Case(OK, "full"), check.ADMITTED):
            log = Path(tmp) / case.model
            log.mkdir()
            target, calls = check.observe(ROOT, ENTRY, case, log)
            check.validate(target, calls)
            require(target.files == {ENTRY: SOURCES[ENTRY]}, "unexpected source or imports")
            stock, installed = calls["ordinary"], calls["f0"]
            # Retain the checked reports and process counts, excluding timing
            # and resource samples that vary between independent executions.
            ordinary = {k: v for k, v in stock["report"].items() if k not in ("seconds", "trace")}
            attempts = []
            for attempt in installed["attempts"]:
                record = {k: attempt[k] for k in ("model", "request", "route", "status", "reason", "statement")}
                for stage in ("replay", "audit"):
                    count = attempt[stage]["processes"]
                    require(type(count) is int and count >= 0, "invalid process count")
                    record[stage] = count
                attempts.append(record)
            cases[case.model] = dict(request=target.request, files=target.files,
                                     occurrences=stock["source_assumptions"],
                                     ordinary=[stock["exit"], ordinary], command=stock["command"],
                                     installed=[installed["exit"], installed["report"]],
                                     experimental_command=installed["command"], attempts=attempts)
    return cases


def collect(revision: str, checker: driver.Checker) -> tuple[dict, driver.Result]:
    tree = checkout(revision)
    pins = tools()
    cases = decode(subprocess.check_output([sys.executable, "-E", "-B", __file__, "--observe"]))
    good, bad = cases[OK], cases[BAD]
    require(good["request"] != bad["request"], "duplicate request")

    checked = checker.run(ROOT, ENTRY, BAD)
    require(encode([checked.code, checked.raw]) == encode(bad["installed"]), "different installed result")
    require(checked.observed["failure"] == bad["ordinary"][1]["outcome"]["name"], "typed outcome mismatch")
    receipt = checked.receipt
    require(receipt is not None and receipt["request"] == bad["request"], "missing or stale precondition")
    occurrence = {k: receipt[k] for k in ("position", "index", "name")}
    require(encode([occurrence]) == encode(bad["occurrences"]), "wrong inherited occurrence")
    bad["observer"] = {k: checked.observed[k] for k in ("model", "names", "failure")}
    bad["precondition"] = receipt
    require(checkout(revision) == tree, "source tree changed")
    require(tools() == pins, "tools changed during collection")
    return dict(id="setting.assumptions", diagnostic="precondition", revision=revision, tree=tree,
                tools=pins, profile=driver.PROFILE, entry=ENTRY, cases=cases), checked


def verify(raw: bytes, fresh: dict, checked: driver.Result) -> None:
    supplied = decode(raw)
    cases = supplied.get("cases")
    require(isinstance(cases, dict) and cases.keys() == {OK, BAD}, "expected both sides")
    require(isinstance(cases[BAD], dict), "invalid negative")
    checked.verify(cases[BAD].get("precondition"))
    # Canonical JSON comparison distinguishes false, 0 and 0.0 at every depth.
    require(encode(supplied) == encode(fresh), "pair differs from fresh evidence")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("revision")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", type=Path)
    mode.add_argument("--prepare", nargs=2, metavar=("DESTINATION", "COMMIT_HEX"))
    args = parser.parse_args()
    if args.prepare:
        destination, commit = args.prepare
        print(prepare(ROOT, Path(destination), args.revision, commit))
        return
    checkout(args.revision)
    raw = args.verify.read_bytes() if args.verify else None
    with TemporaryDirectory() as tmp, redirect_stdout(sys.stderr):
        packet, checked = collect(args.revision, driver.Checker(Path(tmp)))
        if raw is not None:
            verify(raw, packet, checked)
    if raw is None:
        print(encode(packet).decode())
    else:
        print("verified setting.assumptions precondition pair", args.revision)


if __name__ == "__main__":
    if sys.argv[1:] == ["--observe"]:
        with redirect_stdout(sys.stderr):
            observed = observations()
        print(encode(observed).decode())
    else:
        main()

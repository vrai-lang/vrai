"""Exercise the real CLI, exporter and supervisor with a guard double.

Run only in a disposable test installation. These are process contract
tests. No result here is evidence for any Spock model.
"""

import json
import os
from pathlib import Path
import resource
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch


def guard(args: list, *, cwd: Path, capture_output: bool) -> subprocess.CompletedProcess:
    if not capture_output:
        raise ValueError("guard output must be captured")
    mode = Path("case").read_text()
    leaf = Path(args[-1]).stem
    raw = json.loads((cwd / "surface.json").read_text())
    model = (cwd / "selection").read_text()
    proposal = cwd / "proposal.json"
    claim = cwd / "claim.json"
    scope = dict(entry=raw["entry"], selection=model, deadlock=False, generated=0,
                 invariants=[["State", "no_lost_update"]], assumptions=[])
    states = ["transport fixture"] * (2 if mode in ("replay", "pair") else 1)
    cause = dict(invariant=dict(owner="State", member="no_lost_update", occurrence=0, slot=0))
    outcome = 0
    message = b""
    if leaf in ("FiniteGenerate", "DriverGenerate", "FilteredGenerate"):
        if mode == "plain-stop":
            proposal.write_text(json.dumps(dict(outcome="inconclusive", reason="more than 1024 states")))
            return subprocess.CompletedProcess(args, 0, b"", json.dumps(dict(
                exit=0, stop_reason=None, mode="direct", peak_bytes=1234, wall=1.5)).encode())
        if mode.startswith("cap"):
            limit = int((cwd / "limit").read_text())
            if mode == "cap-source":
                path = Path("../sample.spock")
                path.write_text(path.read_text() + "\n")
            proposal.write_text(json.dumps(dict(outcome="inconclusive", reason="test frontier",
                cap=dict(stage="initial" if mode == "cap-start" else "successor",
                         limit=limit, admitted=limit - int(mode == "cap-bad")))))
            return subprocess.CompletedProcess(args, 0, b"", json.dumps(dict(
                exit=0, stop_reason=None, mode="direct", peak_bytes=1234, wall=1.5)).encode())
        # Opaque stand-in for a tree. Only the test double treats this as evidence.
        proposal.write_text(json.dumps({"outcome": "candidate"}))
        evidence = (dict(failure=dict(reason=cause, trace=states)) if mode == "replay" else
                    dict(closure=dict(states=states)))
        artifact = dict(surface=raw, selection=model, evidence=evidence)
        (cwd / "candidate.json").write_text(json.dumps(artifact))
    elif leaf in ("FiniteVerify", "FilteredVerify"):
        if leaf == "FilteredVerify":
            filters = [["State", "admits"]]
            if mode == "filter-name":
                filters = [["State", "terminated"]]
            if mode == "filter-count":
                filters *= 2
            if mode != "filter-missing":
                scope["constraints"] = filters
        if json.loads((cwd / "candidate.json").read_text())["surface"] != raw:
            raise ValueError("transport changed the candidate graph")
        if mode == "drift":
            Path("DriverProbe.lean").write_text("changed during verification")
        if mode == "source":
            Path("../sample.spock").write_text(Path("../sample.spock").read_text() + "\n")
        if mode == "wrong":
            scope["invariants"] = [["State", "wrong"]]
        if mode == "exit":
            outcome = 1
        if mode != "missing":
            summary = (dict(candidate="failure", traceStates=len(states), failure=cause)
                       if mode == "replay" else dict(candidate="closure", entries=len(states)))
            claim.write_text(json.dumps(dict(scope, scope="finite safety", **summary)))
    elif leaf == "DriverProbe":
        result = dict(outcome="candidate")
        if mode == "cap-refused":
            result = dict(outcome="unsupported", reason="test domain")
        proposal.write_text(json.dumps(result))
    elif leaf == "InductionSafety" and mode in (
            "open", "cap-open", "cti", "cti-stop", "cti-memory", "proposal-memory"):
        outcome = 1
        message = b"InductionSafety.lean:12:1: error: unsolved goals\nx : Int\nh : x = 3\n"
    elif leaf == "DriverCTI" and mode in ("cti", "cti-stop", "cti-memory", "cap-open"):
        # Even a complete file from a failed diagnostic process must be ignored.
        (cwd / "cti.json").write_text(json.dumps(dict(
            subject=dict(scope, inductive=[]), occurrence=0, pre={"x": 0},
            action=["State::next"], post={"x": 2})))
        outcome = int(mode in ("cti-stop", "cti-memory"))
    elif leaf == "DriverResult":
        if mode == "cap-fifo" and sys.argv[1] == "verify":
            replaced = Path("../fifo-fixture.spock")
            replaced.unlink()
            os.mkfifo(replaced)
        if mode == "cap-error" and sys.argv[1] == "verify":
            outcome = 1
        claim.write_text(json.dumps(dict(scope, inductive=[])))
    status = dict(exit=outcome, stop_reason="wall time" if mode == "timeout" else None,
                  mode="direct", peak_bytes=1234, wall=1.5)
    if leaf == "DriverCTI" and mode == "cti-memory":
        status.update(stop_reason="memory", peak_bytes=(16384 << 20) + 4096)
    return subprocess.CompletedProcess(args, outcome, message, json.dumps(status).encode())


def supervisor() -> None:
    if sys.argv[1] == "propose" and Path("case").read_text() == "short":
        # Closing before a large witness is written must defeat a well-formed reply.
        sys.stdin.close()
        print(json.dumps(dict(conclusion=dict(status="unsupported", reason="early", affected=[]),
                              artifact=None)))
        return
    # Darwin includes the waited guard's descendants in the child high-water mark.
    mode = Path("case").read_text()
    if mode in ("cti-memory", "proposal-memory"):
        peak = 1234

        def measured_guard(args: list, **kwargs) -> subprocess.CompletedProcess:
            nonlocal peak
            result = guard(args, **kwargs)
            if Path(args[-1]).stem == ("DriverCTI" if mode == "cti-memory" else "InductionSafety"):
                peak = (16384 << 20) + 4096
            return result

        def usage(which: int) -> SimpleNamespace:
            value = peak if which == resource.RUSAGE_CHILDREN else 1024
            return SimpleNamespace(ru_maxrss=value if sys.platform == "darwin" else value // 1024)

        with patch.object(subprocess, "run", measured_guard), patch.object(resource, "getrusage", usage):
            runpy.run_path("worker.py", run_name="__main__")
        return
    with patch.object(subprocess, "run", guard):
        runpy.run_path("worker.py", run_name="__main__")


def corrupt_reports(result: dict, pending: dict, rejected: dict) -> None:
    """Corrupt only the process boundary after observing real CLI replies."""
    from driver_cases import check

    invalid = {
        "certified with incomplete exit": dict(result, exit=15),
        "incomplete with receipt": dict(pending, evidence=dict(
            pending["evidence"], receipt=result["evidence"]["receipt"])),
        "missing receipt": dict(result, evidence=dict(result["evidence"], receipt=None)),
        "violation with safe conclusion": dict(result, exit=1, verdict="certified_violation"),
        "evidence on tool error": dict(rejected, evidence=result["evidence"]),
    }
    accepted = []
    for fault, report in invalid.items():
        proc = subprocess.CompletedProcess([], report["exit"], json.dumps(report).encode(), b"")
        with patch.object(subprocess, "run", return_value=proc):
            try:
                check(Path("unused"), Path("sample.spock"), "one_proc", proc.returncode,
                      strategy=report["requested_strategy"])
            except ValueError:
                continue
        accepted.append(fault)
    if accepted:
        raise RuntimeError(f"accepted corrupt reports: {accepted}")


def retry_accounting(result: dict, finite_receipt: str) -> None:
    from copy import deepcopy
    from cohort import score, summarize
    from cohort_sources import Case
    from driver import require

    sample = Case("sample.spock", "one_proc", "control", "atoms",
                  ("State::no_lost_update",), ("initialization", "type_checks"))

    def observe(row: dict) -> dict:
        return score(sample, subprocess.CompletedProcess([], 0, json.dumps(row).encode(), b""), 1)

    valid = observe(result)
    require(valid["status"] == "safe" and summarize([valid])["automated"] == 1,
            f"lost intact retry: {valid}")
    for field in ("order", "history", "cap", "time", "method", "subject", "surface", "phase",
                  "receipt", "strategy", "no_history"):
        row = deepcopy(result)
        if field == "order":
            row["attempts"].reverse()
        elif field == "history":
            row["attempts"][0]["diagnostic"] = "different stop"
        elif field == "cap":
            row["attempts"][0]["cap"]["stage"] = "initial"
        elif field == "time":
            row["wall_ms"] = 120001
        elif field == "method":
            row["evidence"]["method"] = "finite_closure"
        elif field == "subject":
            row["artifact"]["subject"]["invariants"] = []
        elif field == "surface":
            row["artifact"]["surface"]["models"].reverse()
        elif field == "phase":
            del row["verification"][1]
        elif field == "receipt":
            row["evidence"]["receipt"] = finite_receipt
        elif field == "strategy":
            row["strategy"] = "finite"
        else:
            del row["attempts"], row["retry_budget"]
        invalid = observe(row)
        require(invalid["status"] == "invalid_report" and summarize([invalid])["automated"] == 0,
                f"credited altered {field}")


def retry_failures(root: Path, source: Path) -> None:
    from driver import require
    from driver_report import report_for

    problems = []
    for case in ("cap-error", "cap-fifo"):
        (root / "proof-only" / "case").write_text(case)
        fixture = source
        if case == "cap-fifo":
            fixture = source.with_name("fifo-fixture.spock")
            shutil.copyfile(source, fixture)
        try:
            proc = subprocess.run([root / "spock", "check", fixture, "--model", "one_proc",
                                   "--experimental-certify"], capture_output=True, timeout=12)
        except subprocess.TimeoutExpired:
            require(case == "cap-fifo" and fixture.is_fifo(), "timeout before FIFO substitution")
            problems.append("revalidation blocked on FIFO")
            continue
        require(proc.returncode == 150, f"{case}: wrong failure exit")
        row = report_for(proc.stdout, proc.returncode, fixture.name, "one_proc", "auto")
        if case == "cap-fifo":
            require(fixture.is_fifo() and "changed during certification" in row["error"],
                    "wrong FIFO failure")
        if (row["strategy"], row["selection_reason"], row["limits"]["states"]) != (
                "inductive", "successor cap", None):
            problems.append(f"{case}: reported {row['strategy']} on failed induction")
        require(len(row["attempts"]) == 2 and row["attempts"][-1]["status"] == "evidence_failure",
                "missing second failure")
        for mutation in ("order", "strategy", "missing", "reason", "history"):
            bad = json.loads(proc.stdout)
            if mutation == "order":
                bad["attempts"].reverse()
            elif mutation == "strategy":
                bad["strategy"] = "finite"
            elif mutation == "missing":
                del bad["attempts"][0]
            elif mutation == "reason":
                bad["selection_reason"] = "fixed instance"
            else:
                bad["attempts"][0]["diagnostic"] = "other stop"
            try:
                report_for(json.dumps(bad).encode(), 150, fixture.name, "one_proc", "auto")
            except ValueError:
                continue
            problems.append(f"{case}: accepted altered {mutation}")
    require(not problems, str(problems))


def retry_cases(root: Path, source: Path, filtered: Path, finite_receipt: str) -> None:
    from driver_cases import check, expect

    cli = root / "spock"
    mode = root / "proof-only" / "case"
    mode.write_text("cap")
    result = check(cli, source, "one_proc", 0)
    expect([r["strategy"] for r in result["attempts"]], ["finite", "inductive"])
    expect(result["strategy"], "inductive")
    expect(result["evidence"]["method"], "induction")
    retry_accounting(result, finite_receipt)
    for call in (check(cli, source, "one_proc", 15, strategy="finite"),
                 check(cli, source, "one_proc", 15, "--max-distinct", "1024"),
                 check(cli, source, "one_proc", 15, "--max-distinct", "1"),
                 check(cli, filtered, "one_proc", 15)):
        expect(len(call["attempts"]), 1)
        expect(call["strategy"], "finite")
    mode.write_text("cap-start")
    expect(check(cli, source, "one_proc", 15)["retry_skipped"], "initial frontier")
    mode.write_text("plain-stop")
    expect(len(check(cli, source, "one_proc", 15)["attempts"]), 1)
    mode.write_text("cap-refused")
    refused = check(cli, source, "one_proc", 15)
    expect(refused["strategy"], "finite")
    expect(refused["attempts"][1]["status"], "unsupported")
    expect(refused["evidence"]["conclusion"]["obligation"], "test frontier")
    mode.write_text("cap-open")
    opened = check(cli, source, "one_proc", 15)
    expect(opened["strategy"], "inductive")
    expect(opened["evidence"]["conclusion"]["obligation"], "InductionSafety: x : Int h : x = 3")
    for bad in ("cap-bad", "cap-source"):
        mode.write_text(bad)
        failed = check(cli, source, "one_proc", 150)
        expect(len(failed["attempts"]), 1)
        expect(failed["attempts"][-1]["status"], "evidence_failure")
        if bad == "cap-source":
            expect("changed during certification" in failed["error"], True)


def cases(installed: Path, root: Path) -> None:
    from driver_cases import SPECS, check, contains, expect, filtered_fixture

    cli = root / "spock"
    shutil.copyfile(installed / "spock", cli)
    cli.chmod(0o700)
    bundle = root / "proof-only"
    bundle.mkdir()
    for name in ("python", "surface_ast_dump", "runner"):
        (bundle / name).symlink_to(installed / "proof-only" / name)
    for template in (installed / "proof-only").glob("*.lean"):
        shutil.copy(template, bundle)
    shutil.copy(installed / "proof-only" / "driver.py", bundle / "worker.py")
    shutil.copy(__file__, bundle / "driver.py")
    source = root / "sample.spock"
    shutil.copy(SPECS / "lost_update.spock", source)
    mode = bundle / "case"

    retry_failures(root, source)
    mode.write_text("normal")
    result = check(cli, source, "one_proc", 0)
    expect(result["evidence"]["method"], "finite_closure")
    expect(result["verification"][0]["phase"], "FiniteVerify")
    filtered = filtered_fixture(root, "self.x == 0")
    constrained = check(cli, filtered, "one_proc", 0)
    expect(constrained["verification"][0]["phase"], "FilteredVerify")
    retry_cases(root, source, filtered, result["evidence"]["receipt"])
    for change in ("filter-name", "filter-count", "filter-missing"):
        mode.write_text(change)
        check(cli, filtered, "one_proc", 150)
    mode.write_text("normal")
    fixed = check(cli, source, "one_proc", 0, strategy="inductive")
    expect(fixed["evidence"]["method"], "induction")
    mode.write_text("open")
    pending = check(cli, source, "one_proc", 15, strategy="inductive")
    expect(pending["evidence"]["conclusion"]["obligation"], "InductionSafety: x : Int h : x = 3")
    for case in ("cti", "cti-stop", "cti-memory"):
        mode.write_text(case)
        answer = check(cli, source, "one_proc", 15, strategy="inductive")
        goal = answer["evidence"]["conclusion"]["obligation"]
        original = pending["evidence"]["conclusion"]["obligation"]
        if case == "cti":
            contains(goal, original + " | counterexample to induction (reachability unknown)")
            contains(goal, "State::no_lost_update")
        else:
            expect(goal, original)
    mode.write_text("proposal-memory")
    rejected = check(cli, source, "one_proc", 150, strategy="inductive")
    contains(rejected["error"], "invalid proposal RSS")
    mode.write_text("short")
    witness = root / "large.json"
    witness.write_text(json.dumps("a" * (2 * 1024 * 1024)))
    short = check(cli, source, "one_proc", 150, "--witness", str(witness))
    corrupt_reports(result, pending, short)
    contains(short["error"].lower(), "pipe")
    for failure in ["timeout", "missing", "wrong", "exit", "source", "drift"]:
        mode.write_text(failure)
        rejected = check(cli, source, "one_proc", 150)
        if failure in ("source", "drift"):
            contains(rejected["error"], "changed during certification")


if __name__ == "__main__":
    if Path(__file__).name == "driver.py":
        supervisor()
    else:
        with TemporaryDirectory(dir="/private/tmp") as folder:
            cases(Path(sys.argv[1]).resolve(), Path(folder))

"""Installed #582 controls: typed finite-only outcomes, failures and historical reports.

Arguments: a fresh installation of this branch, an unchanged installation of its base
for historical reports, and a fresh output directory. Every case runs the installed CLI
and asserts the exit and typed fields, never diagnostic text. Process doubles run only
in disposable copies of the installation.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys

# The double runs inside an installation, so repository modules load only for the controls.
FINITE_ONLY = "finite_only"
SPECS = Path(__file__).resolve().parents[3] / "spock" / "specs"
LOST = SPECS / "lost_update.spock"
SIMPLE = SPECS / "simple.spock"
INTERFACE = SPECS / "asynch_interface.spock"


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def expect(actual: object, expected: object, what: str) -> None:
    require(actual == expected, f"{what}: expected {expected!r}, observed {actual!r}")


def run(cli: Path, source: Path, model: str, exit_code: int, *options: str,
        strategy: str = FINITE_ONLY) -> dict:
    flag = "--experimental-certify" + ("" if strategy == "auto" else "=" + strategy.replace("_", "-"))
    proc = subprocess.run([cli, "check", source, "--model", model, flag, *options], capture_output=True)
    from driver_report import report_for

    result = report_for(proc.stdout, proc.returncode, source.name, model, strategy)
    expect(proc.returncode, exit_code, f"{source.name}/{model} exit ({result.get('error')})")
    print(source.name, model, strategy, result["verdict"], status(result), flush=True)
    return result


def status(result: dict) -> str | None:
    evidence = result.get("evidence")
    return evidence and evidence["conclusion"]["status"]


def edit(out: Path, original: Path, name: str, *pairs: tuple[str, str]) -> Path:
    text = original.read_text()
    for old, new in pairs:
        require(text.count(old) == 1, f"expected one edit site for {name}: {old}")
        text = text.replace(old, new)
    path = out / (name + ".spock")
    path.write_text(text)
    return path


def disposable(installation: Path, root: Path, wall_ms: int | None, double: str | None = None) -> Path:
    """A copy of the installation. Only the CLI, small files and an optional double differ."""
    root.mkdir(parents=True)
    shutil.copyfile(installation / "spock", root / "spock")
    (root / "spock").chmod(0o700)
    source, bundle = installation / "proof-only", root / "proof-only"
    bundle.mkdir()
    for item in source.iterdir():
        if item.name in ("modules", "python", "surface_ast_dump", "runner"):
            (bundle / item.name).symlink_to(item)
        elif item.is_file() and item.name != "finite-only.json":
            shutil.copyfile(item, bundle / item.name)
    if wall_ms is not None:
        (bundle / "finite-only.json").write_text(json.dumps(
            dict(wall_ms=wall_ms, measurement="test envelope, not a measurement")))
    if double is not None:
        (bundle / "driver.py").rename(bundle / "worker.py")
        shutil.copyfile(__file__, bundle / "driver.py")
        (bundle / "case").write_text(double)
    return root / "spock"


# ---------------------------------------------------------------------------------------
# Process double. Installed as driver.py in a disposable copy, with the real driver as
# worker.py beside it.
# ---------------------------------------------------------------------------------------

def reply_status(stdout: bytes) -> str | None:
    try:
        return json.loads(stdout)["conclusion"]["status"]
    except (ValueError, KeyError, TypeError):
        return None


def double() -> None:
    mode = Path("case").read_text()
    phase = sys.argv[1]
    # Markers show the controls which phase the double reached, without reading diagnostics.
    Path("reached-" + phase).touch()
    if (mode, phase) in (("kill-propose", "propose"), ("kill-verify", "verify")):
        os.kill(os.getpid(), signal.SIGKILL)
    if mode == "guard-memory" and phase == "propose":
        # A guard stop for host memory pressure reaches run_leaf as a stopped leaf.
        import runpy
        from unittest.mock import patch

        def stopped(args: list, **kwargs) -> subprocess.CompletedProcess:
            status = dict(exit=None, stop_reason="memory pressure", mode="direct",
                          peak_bytes=1234, wall=1.0)
            return subprocess.CompletedProcess(args, 137, b"", json.dumps(status).encode())

        with patch.object(subprocess, "run", stopped):
            runpy.run_path("worker.py", run_name="__main__")
        return
    raw = sys.stdin.buffer.read()
    if mode == "deadline" and phase == "propose":
        deadline_probe(raw)
    proc = subprocess.run([sys.executable, "-I", "-B", "worker.py", phase],
                          input=raw, capture_output=True)
    sys.stderr.buffer.write(proc.stderr)
    if proc.returncode or phase != "propose" or not mode.startswith("stop-") or (
            reply_status(proc.stdout) != "inconclusive"):
        sys.stdout.buffer.write(proc.stdout)
        sys.exit(proc.returncode)
    reply = json.loads(proc.stdout)
    Path("mutated").touch()
    conclusion = reply["conclusion"]
    stop = conclusion.get("stop")
    if mode == "stop-limit":
        stop.update(limit=512, observed=512)
    elif mode == "stop-cap":
        reply["cap"].update(limit=512, admitted=512)
    elif mode == "stop-open":
        conclusion["stop"] = dict(kind="open_goal")
    elif mode == "stop-untyped":
        del conclusion["stop"]
    elif mode == "stop-phase":
        stop["phase"] = "verification"
    elif mode == "stop-hybrid":
        conclusion["failure"] = dict(kind="init_fault")
    elif mode == "stop-stage":
        stop["stage"] = "initial"
    elif mode == "stop-nocap":
        reply["cap"] = None
    elif mode == "stop-timecap":
        conclusion["stop"] = dict(kind="exhausted", resource="time", phase="search",
                                  limit_ms=600000, observed_ms=600001)
    elif mode == "stop-inject":
        conclusion["stop"] = dict(kind="exhausted", resource="states", phase="search",
                                  stage="successor", limit=1, observed=1)
    sys.stdout.buffer.write(json.dumps(reply).encode())


DEADLINE_CASE = """import DriverSearch
open F0029.Finite.DriverSearch Lean

/-- The search under a deadline that counts its own checks instead of milliseconds. -/
def counted (limit : Option Nat) : IO String := do
  let (_, g, name) ← F0029.Finite.input
  let calls ← IO.mkRef 0
  let clock := limit.map fun n => ({ limit := n, elapsed := do
    calls.modify (· + 1); calls.get } : Deadline)
  match ← (propose g name 1024 false clock).run with
  | .ok (.closure states) => return s!"closure {states.length}"
  | .ok _ => return "failure"
  | .error stop => return stop.json.compress

#eval show IO Unit from do
  let free ← counted none
  let some states := if free.startsWith "closure " then (free.drop 8).toNat? else none
    | throw (IO.userError free)
  let after ← counted (some (states + 1))
  let at_ ← counted (some states)
  IO.FS.writeFile "deadline.json"
    (Json.mkObj [("states", toJson states), ("after", .str after), ("at", .str at_)]).compress
"""


def deadline_probe(raw: bytes) -> None:
    """Run the installed search on this request with a counting deadline."""
    sys.path.insert(0, str(Path.cwd()))
    import tempfile
    import worker

    q = worker.decode(raw)["request"]
    with tempfile.TemporaryDirectory(dir="/private/tmp") as directory:
        work = Path(directory)
        worker.prepare(work, q)
        (work / "DeadlineCase.lean").write_text(DEADLINE_CASE)
        proc = subprocess.run([sys.executable, "-B", str(worker.runner()), "--lean-path",
                               f"{work}:{worker.MODULES}", str(worker.LEAN), "-j1", "-M16384",
                               "DeadlineCase.lean"], cwd=work, capture_output=True)
        result = work / "deadline.json"
        Path("deadline.json").write_bytes(result.read_bytes() if proc.returncode == 0 and result.exists()
                                          else json.dumps(dict(error=(proc.stdout + proc.stderr)[-2000:]
                                                               .decode(errors="replace"))).encode())


# ---------------------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------------------

def deadline_order(installation: Path, root: Path) -> None:
    """A search that runs out of states is finished, even when its deadline has passed."""
    cli = disposable(installation, root, 600000, "deadline")
    run(cli, LOST, "one_proc", 0)
    probe = json.loads((root / "proof-only" / "deadline.json").read_text())
    require("error" not in probe, f"deadline probe failed: {probe.get('error')}")
    states = probe["states"]
    require(type(states) is int and states > 0, "deadline probe found no states")
    expect(probe["after"], f"closure {states}", "finished search past its deadline")
    expect(json.loads(probe["at"]).get("wall"), dict(limit_ms=states, observed_ms=states),
           "deadline reached at the last state")


def reader_cross_checks(result: dict) -> None:
    """A saved /3 stop must agree with its limits and its attempt's cap, not only in shape."""
    from driver_report import report_for

    def stop_values(r: dict) -> None:
        r["evidence"]["conclusion"]["stop"].update(limit=7, observed=7)

    def stage(r: dict) -> None:
        r["evidence"]["conclusion"]["stop"]["stage"] = "initial"

    def time(r: dict) -> None:
        r["evidence"]["conclusion"]["stop"] = dict(kind="exhausted", resource="time", phase="search",
                                                   limit_ms=5, observed_ms=1)

    report_for(json.dumps(result).encode(), 15, LOST.name, "one_proc", FINITE_ONLY)
    refusal = dict(status="unsupported", reason="unsupported construct", affected=[])
    rejected(edited(result, relabel(refusal, dict(status="unsupported", diagnostic=refusal["reason"],
                                                  cap=None))),
             LOST.name, "one_proc", 15, "finite-only rows disagree with the conclusion", "a relabeled cap")
    named = affected_refusal(result)
    rejected(edited(result, relabel(named, dict(status="unsupported", diagnostic=named["reason"], cap=None))),
             LOST.name, "one_proc", 15, "finite-only rows disagree with the conclusion",
             "a cap relabeled as a refusal of one request")
    # Rust's unresolved_request_precedes_an_open_obligation, through a typed stop: the
    # unresolved request prevails and every other row keeps its budget. Hand-edited, since
    # the CLI emits no unresolved requests yet.
    report_for_ok(edited(result, unresolved_refusal(named)), LOST.name, "one_proc")

    def without_cap(r: dict) -> None:
        unresolved_refusal(named)(r)
        r["attempts"][0]["cap"] = None

    rejected(edited(result, without_cap), LOST.name, "one_proc", 15,
             "finite-only rows disagree with the conclusion", "a prevailed states budget with no cap")

    def stop_without_resource(r: dict) -> None:
        del r["evidence"]["conclusion"]["stop"]["resource"]

    def rows_without_resource(r: dict) -> None:
        for row in r["evidence"]["claims"]:
            del row["why"]["resource"]

    rejected(edited(result, stop_without_resource), LOST.name, "one_proc", 15,
             "malformed finite-only stop", "a stop without its resource")
    rejected(edited(result, rows_without_resource), LOST.name, "one_proc", 15,
             "finite-only rows disagree with the conclusion", "budget rows without their resource")
    load = dict(status="load_failure", failure=dict(kind="init_fault"))
    rejected(edited(result, relabel(load, dict(status="load_failure", diagnostic=None, cap=None))),
             LOST.name, "one_proc", 15, "finite-only rows disagree with the conclusion",
             "a cap relabeled as a load failure")
    for edit_report in (stop_values, stage, time):
        bad = json.loads(json.dumps(result))
        edit_report(bad)
        try:
            report_for(json.dumps(bad).encode(), 15, LOST.name, "one_proc", FINITE_ONLY)
        except ValueError as error:
            expect(str(error), "finite-only stop disagrees with its limits or cap", edit_report.__name__)
        else:
            raise RuntimeError(f"the reader accepted an edited stop: {edit_report.__name__}")

def typed_stop(result: dict) -> dict:
    conclusion = result["evidence"]["conclusion"]
    expect(conclusion["status"], "inconclusive", "status")
    expect(result["evidence"]["schema"], "vrai.evidence-report/3", "schema")
    expect(len(result["attempts"]), 1, "attempts")
    require(result["retry_budget"] is None and "retry_skipped" not in result, "finite-only retried")
    return conclusion["stop"]


def cooperative_exhaustion(cli: Path, quick: Path) -> None:
    result = run(cli, LOST, "one_proc", 15, "--max-distinct", "1")
    stop = typed_stop(result)
    expect(stop, dict(kind="exhausted", resource="states", phase="search", stage="successor",
                      limit=1, observed=1), "successor cap")
    reader_cross_checks(result)
    stop = typed_stop(run(cli, INTERFACE, "three_data", 15, "--max-distinct", "1"))
    expect((stop["resource"], stop["stage"], stop["limit"]), ("states", "initial", 1), "initial cap")
    result = run(cli, LOST, "two_procs", 15, "--max-distinct", "1")
    expect(result["limits"]["wall_ms"], 600000, "effective wall")
    # A one millisecond envelope stops the search cooperatively, after loading.
    stop = typed_stop(run(quick, SIMPLE, "five", 15))
    expect((stop["resource"], stop["phase"], stop["limit_ms"]), ("time", "search", 1), "wall stop")
    require(type(stop["observed_ms"]) is int and stop["observed_ms"] >= 1, "wall stop below limit")


def load_failures(cli: Path, out: Path) -> None:
    cases = {
        "assumption_rejected": (edit(out, SIMPLE, "rejected", ("const N = 5;", "const N = 0;")), "five"),
        "assumption_fault": (edit(out, SIMPLE, "faulting", ("    N >= 1\n", "    N / (N - 5) >= 1\n")),
                             "five"),
        "constant_fault": (edit(out, SIMPLE, "constant", ("const N: Int;\n",
                                                          "const N: Int;\n\nconst UNUSED: Int = N / (N - 5);\n")),
                           "five"),
        "init_fault": (edit(out, LOST, "init", ("            x: 0,\n",
                                                 "            x: 1 / ({ p -> 1 for p: Proc }.len() - 1),\n")),
                       "one_proc"),
    }
    # The plain checker reports no initial state here, but the F0029 frontend refuses a
    # require in init before search (a completeness gap, not an exclusion). Until it
    # translates, the empty start set can only be refused, never inconclusive or a verdict.
    empty = edit(out, INTERFACE, "empty", (
        "any val: Data, rdy in 0..=1 { State { val, rdy, ack: rdy } }",
        "any val: Data, rdy in 0..=1 { require rdy == 2; State { val, rdy, ack: rdy } }"))
    result = run(cli, empty, "three_data", 15)
    conclusion = result["evidence"]["conclusion"]
    require(conclusion["status"] == "unsupported" or conclusion == dict(
        status="load_failure", failure=dict(kind="no_initial_state")), "empty start set")
    for kind, (source, model) in cases.items():
        result = run(cli, source, model, 15)
        evidence = result["evidence"]
        expect(evidence["schema"], "vrai.evidence-report/3", "schema")
        expect(evidence["conclusion"]["status"], "load_failure", kind)
        expect(evidence["conclusion"]["failure"]["kind"], kind, "load failure kind")
        require(evidence["receipt"] is None and result["artifact"] is None, f"{kind} carries evidence")
        require(all(row["status"] == "unchecked" for row in evidence["claims"] + evidence["mandatory"]),
                f"{kind} claims a result")
        if kind in ("assumption_rejected", "constant_fault"):
            load_value_checks(result, model)
        if kind == "assumption_rejected":
            relabel_checks(result, source.name, model)


def rejected(result: dict, entry: str, model: str, exit_code: int, reason: str, what: str) -> None:
    from driver_report import report_for

    try:
        report_for(json.dumps(result).encode(), exit_code, entry, model, FINITE_ONLY)
    except ValueError as error:
        expect(str(error), reason, what)
    else:
        raise RuntimeError(f"the reader accepted {what}")


def edited(result: dict, change) -> dict:
    copy = json.loads(json.dumps(result))
    change(copy)
    return copy


def load_value_checks(result: dict, model: str) -> None:
    """Load-failure fields carry the values the Rust decoder accepts, not only the keys."""
    entry = result["evidence"]["identity"]["model"]["entry"]
    field = "index" if "index" in result["evidence"]["conclusion"]["failure"] else "key"
    bad = ("zero", -3, True, None) if field == "index" else (None, "", 3)
    for value in bad:
        def change(r: dict, value=value) -> None:
            r["evidence"]["conclusion"]["failure"][field] = value
        rejected(edited(result, change), entry, model, 15, "malformed load failure", f"{field}={value!r}")


def relabel(status: dict, row: dict):
    """Rewrite only the conclusion and the attempt row, as a relabeling attack would."""
    def change(r: dict) -> None:
        r["evidence"]["conclusion"] = dict(status)
        r["attempts"][0].update(row)
    return change


def relabel_checks(result: dict, entry: str, model: str) -> None:
    refusal = dict(status="unsupported", reason="unsupported construct", affected=[])
    rejected(edited(result, relabel(refusal, dict(status="unsupported", diagnostic=refusal["reason"]))),
             entry, model, 15, "finite-only rows disagree with the conclusion", "a relabeled load failure")
    named = affected_refusal(result)
    rejected(edited(result, relabel(named, dict(status="unsupported", diagnostic=named["reason"]))),
             entry, model, 15, "finite-only rows disagree with the conclusion",
             "a load failure relabeled as a refusal of one request")
    # Positive controls, hand-edited from CLI output because the CLI emits no unresolved
    # requests yet. Each follows the rows Rust derives from the candidate conclusion.
    # An unresolved request that prevailed over this load failure.
    report_for_ok(edited(result, unresolved_refusal(named)), entry, model)
    # A candidate refusal naming a resolved request: Rust marks only that row refused.
    report_for_ok(edited(result, resolved_refusal(named)), entry, model)
    malformed_row_checks(result, entry, model)


def affected_refusal(result: dict) -> dict:
    key = result["evidence"]["claims"][0]["subject"]["key"]
    return dict(status="unsupported", reason="unknown name", affected=[key])


def unresolved_refusal(named: dict):
    def change(r: dict) -> None:
        relabel(named, dict(status="unsupported", diagnostic=named["reason"]))(r)
        row = r["evidence"]["claims"][0]
        row["subject"]["resolution"] = dict(unresolved=dict(reason=named["reason"]))
        row.update(status="unsupported", why=dict(reason="unresolved", detail=named["reason"]))
    return change


def resolved_refusal(named: dict):
    def change(r: dict) -> None:
        relabel(named, dict(status="unsupported", diagnostic=named["reason"]))(r)
        r["evidence"]["claims"][0].update(status="unsupported",
                                          why=dict(reason="refused", detail=named["reason"]))
        for other in r["evidence"]["claims"][1:] + r["evidence"]["mandatory"]:
            other["why"]["detail"] = named["reason"]
    return change


def report_for_ok(result: dict, entry: str, model: str) -> None:
    from driver_report import report_for

    report_for(json.dumps(result).encode(), result["exit"], entry, model, FINITE_ONLY)


def malformed_row_checks(result: dict, entry: str, model: str) -> None:
    """A malformed row is a malformed report, never a crash of the reader."""
    def no_why(r: dict) -> None:
        del r["evidence"]["claims"][0]["why"]

    def null_why(r: dict) -> None:
        r["evidence"]["mandatory"][0]["why"] = None

    def listed_row(r: dict) -> None:
        r["evidence"]["claims"][0] = ["unchecked"]

    for change in (no_why, null_why, listed_row):
        rejected(edited(result, change), entry, model, 15, "malformed finite-only row", change.__name__)


def replayed_faults(cli: Path, out: Path) -> None:
    overflow = edit(out, LOST, "overflow", ("x: 0,", "x: 9223372036854775807,"))
    result = run(cli, overflow, "one_proc", 1)
    conclusion = result["evidence"]["conclusion"]
    expect((conclusion["status"], conclusion["failure"]), ("required_violation", "stepFault"), "step fault")
    require(result["evidence"]["receipt"] and result["verification"], "fault without kernel receipt")
    fault = edit(out, LOST, "predicate", ("self.x == self.pc.len()", "self.x + 9223372036854775807 == 0"))
    conclusion = run(cli, fault, "one_proc", 1)["evidence"]["conclusion"]
    expect(conclusion["failure"], dict(predicateFault=dict(slot=0)), "predicate fault")
    conclusion = run(cli, LOST, "two_procs", 1)["evidence"]["conclusion"]
    expect(conclusion["status"], "violation", "invariant replay")
    safe = run(cli, LOST, "one_proc", 0)
    expect(safe["evidence"]["method"], "finite_closure", "finite-only safety")
    # A decisive conclusion carries only its own fields.
    violation = run(cli, LOST, "two_procs", 1)
    for row, code in ((safe, 0), (violation, 1)):
        def change(r: dict) -> None:
            r["evidence"]["conclusion"]["stop"] = dict(kind="open_goal")
        rejected(edited(row, change), LOST.name, row["evidence"]["identity"]["model"]["binding"]["model"],
                 code, "unexpected conclusion fields", f"a stop on exit {code}")


def refusals_and_configuration(installation: Path, cli: Path, out: Path) -> None:
    constrained = edit(out, LOST, "constrained",
                       ("    fn terminated", "    fn admits(self) -> Bool { self.x == 0 }\n\n    fn terminated"),
                       ("    invariants = [State::no_lost_update];\n    deadlock = false;\n}\n\n// Only one",
                        "    invariants = [State::no_lost_update];\n    deadlock = false;\n"
                        "    constraints = [State::admits];\n}\n\n// Only one"))
    expect(status(run(cli, constrained, "two_procs", 15)), "unsupported", "constraints refusal")
    # No envelope is an installation failure, never a source refusal.
    missing = run(installation / "spock", LOST, "one_proc", 150)
    require("finite-only wall envelope" in missing["error"], "wrong configuration failure")


def failures(installation: Path, root: Path) -> None:
    for case, source, model, options in (
            ("kill-propose", LOST, "one_proc", ()),
            ("guard-memory", LOST, "one_proc", ()),
            ("kill-verify", LOST, "one_proc", ()),
            ("stop-limit", LOST, "one_proc", ("--max-distinct", "1")),
            ("stop-cap", LOST, "one_proc", ("--max-distinct", "1")),
            ("stop-open", LOST, "one_proc", ("--max-distinct", "1")),
            ("stop-untyped", LOST, "one_proc", ("--max-distinct", "1")),
            ("stop-phase", LOST, "one_proc", ("--max-distinct", "1")),
            ("stop-hybrid", LOST, "one_proc", ("--max-distinct", "1"))):
        cli = disposable(installation, root / case, 600000, case)
        result = run(cli, source, model, 150, *options)
        require(result.get("evidence") is None and result.get("artifact") is None,
                f"{case} produced evidence")
        reached(root / case, case)
    # Only the CLI's comparison of the typed stop with the attempt's cap catches these.
    for case in ("stop-stage", "stop-nocap", "stop-timecap"):
        cli = disposable(installation, root / case, 600000, case)
        result = run(cli, LOST, "one_proc", 150, "--max-distinct", "1")
        require("typed stop and finite state cap disagree" in result["error"], f"{case}: {result['error']}")
        reached(root / case, case)
    # A typed stop under an experimental strategy is malformed too.
    cli = disposable(installation, root / "experimental-stop", 600000, "stop-inject")
    run(cli, LOST, "one_proc", 150, "--max-distinct", "1", strategy="finite")
    reached(root / "experimental-stop", "stop-inject")
    # The same double passes real proposals through unchanged.
    cli = disposable(installation, root / "pass", 600000, "pass")
    stop = typed_stop(run(cli, LOST, "one_proc", 15, "--max-distinct", "1"))
    expect((stop["resource"], stop["limit"]), ("states", 1), "pass-through stop")
    run(cli, LOST, "one_proc", 0)
    reached(root / "pass", "pass")


def reached(root: Path, case: str) -> None:
    """The double reached the phase or mutation the case is about."""
    bundle = root / "proof-only"
    marker = {"kill-propose": "reached-propose", "guard-memory": "reached-propose",
              "kill-verify": "reached-verify", "pass": "reached-verify"}.get(case, "mutated")
    require((bundle / marker).exists(), f"{case}: the double never reached {marker}")


def historical(installation: Path, baseline: Path, out: Path) -> None:
    """Reports from the unchanged base keep their /2 meaning. Replay needs matching tools."""
    import production_cases
    from driver_report import report_for

    old = baseline / "spock"
    rejected = edit(out, SIMPLE, "historical-rejected", ("const N = 5;", "const N = 0;"))
    overflow = edit(out, LOST, "historical-overflow", ("x: 0,", "x: 9223372036854775807,"))
    rows = {
        "safe": (run(old, LOST, "one_proc", 0, strategy="finite"), LOST, "one_proc", "finite"),
        "cap": (run(old, LOST, "one_proc", 15, "--max-distinct", "1", strategy="finite"),
                LOST, "one_proc", "finite"),
        "load": (run(old, rejected, "five", 15, strategy="finite"), rejected, "five", "finite"),
        # Decisive /2 reports also meet the exact-field rule.
        "violation": (run(old, LOST, "two_procs", 1, strategy="finite"), LOST, "two_procs", "finite"),
        "required": (run(old, overflow, "one_proc", 1, strategy="finite"), overflow, "one_proc", "finite"),
    }
    # The base reports a load failure as inconclusive text. It is never upgraded.
    expect(status(rows["load"][0]), "inconclusive", "historical load failure")
    for name, (row, source, model, strategy) in rows.items():
        expect(row["evidence"]["schema"], "vrai.evidence-report/2", name)
        report_for(json.dumps(row).encode(), row["exit"], source.name, model, strategy)
        hybrids = []
        relabeled = json.loads(json.dumps(row))
        relabeled["evidence"]["schema"] = "vrai.evidence-report/3"
        hybrids.append(relabeled)
        if row["exit"] == 15:
            typed = json.loads(json.dumps(row))
            typed["evidence"]["conclusion"]["stop"] = dict(kind="open_goal")
            hybrids.append(typed)
        if name == "load":
            # A consistent attempt row, so only the /2 rule can refuse the typed load failure.
            loaded = json.loads(json.dumps(row))
            loaded["evidence"]["conclusion"] = dict(status="load_failure", failure=dict(kind="init_fault"))
            # The row a finite-only load failure carries: its status, and no diagnostic.
            loaded["attempts"][-1].update(status="load_failure", diagnostic=None)
            try:
                report_for(json.dumps(loaded).encode(), 15, source.name, model, strategy)
            except ValueError as error:
                expect(str(error), "missing refusal or open obligation", "/2 load failure hybrid")
            else:
                raise RuntimeError("accepted a /2 report with a typed load failure")
        for bad in hybrids:
            try:
                report_for(json.dumps(bad).encode(), bad["exit"], source.name, model, strategy)
            except (ValueError, KeyError):
                continue
            raise RuntimeError(f"accepted a hybrid of historical report {name}")
    saved = out / "historical-production.json"
    proc = subprocess.run([old, "check", production_cases.PUBLISH, "--model", "workers",
                           "--experimental-certify", "--family", "Worker"], capture_output=True)
    expect(proc.returncode, 0, "historical production certify")
    saved.write_bytes(proc.stdout)
    production_cases.replay_saved(baseline, out / "replay-baseline", str(saved))
    old_tools = json.loads(proc.stdout)["evidence"]["identity"]["tools"]
    require(old_tools != production_cases.installed_tools(installation), "tool identities did not change")
    try:
        production_cases.replay_saved(installation, out / "replay-changed", str(saved))
    except ValueError:
        print("historical receipt refused under different tool identities", flush=True)
    else:
        raise RuntimeError("replayed a historical receipt under different tool identities")
    # The new installation certifies and replays its own production report.
    fresh = out / "production.json"
    proc = subprocess.run([installation / "spock", "check", production_cases.PUBLISH, "--model", "workers",
                           "--experimental-certify", "--family", "Worker"], capture_output=True)
    expect(proc.returncode, 0, "production certify")
    fresh.write_bytes(proc.stdout)
    production_cases.replay_saved(installation, out / "replay-fresh", str(fresh))


def envelope_is_not_a_tool(installation: Path, root: Path) -> None:
    """Installing the envelope leaves the identities of the other strategies unchanged."""
    cli = disposable(installation, root, None)
    cases = (("finite", (), 0), ("auto", (), 0), ("finite", ("--max-distinct", "1"), 15))
    before = [run(cli, LOST, "one_proc", code, *options, strategy=strategy) for strategy, options, code in cases]
    (root / "proof-only" / "finite-only.json").write_text(json.dumps(
        dict(wall_ms=600000, measurement="test envelope, not a measurement")))
    for (strategy, options, code), plain in zip(cases, before):
        enveloped = run(cli, LOST, "one_proc", code, *options, strategy=strategy)
        for key in ("tools", "settings"):
            expect(enveloped["evidence"]["identity"][key], plain["evidence"]["identity"][key],
                   f"{strategy} {key} with an envelope")
        expect(enveloped["limits"], plain["limits"], f"{strategy} limits with an envelope")


def main(installation: Path, baseline: Path, out: Path) -> None:
    out.mkdir(mode=0o700)
    cli = disposable(installation, out / "envelope", 600000)
    quick = disposable(installation, out / "quick", 1)
    cooperative_exhaustion(cli, quick)
    load_failures(cli, out)
    replayed_faults(cli, out)
    refusals_and_configuration(installation, cli, out)
    envelope_is_not_a_tool(installation, out / "identity")
    failures(installation, out / "doubles")
    deadline_order(installation, out / "deadline")
    historical(installation, baseline, out)
    print("outcome controls passed", flush=True)


if __name__ == "driver":
    # Installed modules such as production.py import the real driver by this name.
    from worker import *  # noqa: F401,F403
elif __name__ == "__main__":
    if Path(__file__).name == "driver.py":
        double()
    else:
        main(*(Path(arg).resolve() for arg in sys.argv[1:4]))

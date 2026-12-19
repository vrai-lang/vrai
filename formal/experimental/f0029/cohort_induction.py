"""A second, explicit fixed-induction attempt for each automatic G2 state-cap stop."""

import argparse
from collections import Counter
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from cohort import classify, rescore, summarize
from cohort_packet import assumptions
from cohort_sources import PIN, git
from driver import check_request, digest, encode, induction_claim, require, safe
from driver_report import report_for

PHASES = ["InductionSelect", "InductionInput", "InductionBase", "InductionSafety",
          "InductionAdvance", "DriverResult"]


def capped(row: dict) -> bool:
    return (row["exit"] == 15 and row["status"] == "inconclusive" and row["strategy"] == "finite"
            and row["reason"] in ("initial frontier exceeds 1024 states", "more than 1024 states"))


def installed_tools(installation: Path) -> dict:
    directory = installation / "proof-only"
    python = directory / "python"
    pins = json.loads(subprocess.check_output([python, "-I", "-B", "driver.py", "pins"], cwd=directory))
    checker = digest(encode([digest((directory / "driver.py").read_bytes()), digest(python.read_bytes()), pins]))
    return dict(spock=digest((installation / "spock").read_bytes()),
                exporter=digest((directory / "surface_ast_dump").read_bytes()), checker=checker)


def baseline(installation: Path, capture: Path, out: Path) -> tuple[dict, dict[int, dict]]:
    inventory = json.loads((capture / "inventory.json").read_bytes())
    summary = json.loads((capture / "summary.json").read_bytes())
    version, revision = inventory["corpus"], inventory["source_revision"]
    require(version in ("pinned", "current") and len(revision) == 40
            and all(c in "0123456789abcdef" for c in revision)
            and revision == (PIN if version == "pinned" else inventory["revision"]),
            "wrong baseline source revision")
    tools = installed_tools(installation)
    require(tools["spock"] == inventory["cli_sha256"] and tools["exporter"] == inventory["exporter_sha256"],
            "wrong CLI or exporter")
    rows = rescore(capture, out / "baseline")
    totals = summarize(rows)
    require(not totals["infrastructure"] and all(summary[k] == v for k, v in totals.items()),
            "incomplete or inconsistent baseline")
    eligible = {}
    for i, row in enumerate(rows, 1):
        original = json.loads((capture / f"{i:02}.stdout").read_bytes())
        require(original["evidence"]["identity"]["tools"] == tools, f"{i}: changed installation")
        if capped(row):
            require(original["selection_reason"] == "fixed instance", f"{i}: unexpected selection")
            eligible[i] = row
    info = dict(source_revision=revision, corpus=version, tools=tools, automatic=totals,
                baseline_revision=inventory["revision"],
                manifest_sha256=inventory["manifest_sha256"], eligible=list(eligible),
                baseline_sha256=digest((capture / "results.jsonl").read_bytes()))
    return info, eligible


def invoke(cli: Path, source: Path, model: str, stem: Path) -> dict:
    command = [str(cli), "check", str(source), "--model", model, "--experimental-certify=inductive"]
    # Keep the wait4 result for this PID, including attempts without verifier metrics.
    start = time.monotonic()
    with (stem.with_suffix(".stdout").open("xb") as stdout,
          stem.with_suffix(".stderr").open("xb") as stderr,
          subprocess.Popen(command, stdout=stdout, stderr=stderr) as child):
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    elapsed = time.monotonic() - start
    return dict(command=command, exit=child.returncode, wall_seconds=round(elapsed, 3),
                peak_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
                stdout_sha256=digest(stem.with_suffix(".stdout").read_bytes()))


def assess(first: dict, surface: dict, stdout: bytes, exit_code: int) -> dict:
    previous = first["evidence"]
    old = previous["identity"]
    model = old["model"]
    result = report_for(stdout, exit_code, model["entry"], model["binding"]["model"], "inductive")
    if exit_code == 150:
        return dict(status="evidence_failure", reason=result["error"])
    report = result["evidence"]
    identity = report["identity"]
    require(result["selection_reason"] == "pinned"
            and result["limits"] == dict(memory_mib=16384, states=None, threads=1)
            and report["domain"] == "instance" and result["invocation"] != first["invocation"]
            and identity["certification"] == dict(old["certification"], strategy="inductive")
            and all(identity[k] == old[k] for k in ("model", "graph", "tools", "profile")),
            "different model, installation, domain or guard")
    for field in ("mandatory", "claims"):
        require([r["subject"] for r in report[field]] == [r["subject"] for r in previous[field]],
                "changed request inventory")
    conclusion = report["conclusion"]
    status = conclusion["status"]
    common = dict(invocation=result["invocation"], graph=identity["graph"], cli_ms=result["wall_ms"])
    if exit_code == 15:
        reason = conclusion["reason" if status == "unsupported" else "obligation"]
        require(isinstance(reason, str) and reason.strip(), "invalid diagnostic")
        return dict(common, status=status, reason=reason, category=classify(status, reason))
    require(exit_code == 0 and status == "safe", "fixed induction cannot report a violation")
    phases = result["verification"]
    require([p["phase"] for p in phases] == PHASES and all(
        set(p) == {"phase", "wall", "peak_bytes"} and type(p["peak_bytes"]) is int
        and 0 < p["peak_bytes"] <= 16384 * 2**20 and type(p["wall"]) in (float, int)
        and math.isfinite(p["wall"]) and p["wall"] > 0 for p in phases), "bad induction phases")
    requests = [r["subject"] for r in report["claims"]]
    mandatory = [r["subject"] for r in report["mandatory"]]
    require(all(r["resolution"] == "resolved" for r in requests)
            and all(r["status"] == "established" for r in report["claims"] + report["mandatory"]),
            "unresolved or unestablished obligation")
    # Induction artifacts omit the AST. Re-export it at the baseline revision.
    q = dict(identity=identity, surface=surface, domain="instance", limits=result["limits"],
             requests=requests, mandatory=mandatory,
             assumptions=assumptions(surface, model["binding"]["model"]), inductive=[])
    check_request(q)
    artifact = result["artifact"]
    require(encode(induction_claim(q, artifact["subject"])) == encode(artifact)
            and encode(safe(q)) == encode(conclusion), "induction subject or conclusion mismatch")
    packet = json.dumps(dict(request=q, artifact=artifact), sort_keys=True, ensure_ascii=False,
                        allow_nan=False, separators=(",", ":")).encode()
    require(digest(packet) == report["receipt"], "receipt does not bind induction packet")
    return dict(common, status="safe", receipt=report["receipt"],
                verifier_peak_bytes=max(p["peak_bytes"] for p in phases))


def tally(info: dict, rows: list[dict]) -> dict:
    require([r["index"] for r in rows] == info["eligible"], "missing, duplicated or reordered attempts")
    counts = Counter(r["status"] for r in rows)
    first = info["automatic"]
    return dict(denominator=first["attempts"], baseline_automated=first["automated"],
                attempts=len(rows), outcomes=counts, incremental=counts["safe"],
                combined_automated=first["automated"] + counts["safe"],
                infrastructure=len(rows) - counts["safe"] - counts["unsupported"] - counts["inconclusive"],
                certified=[r["index"] for r in rows if r["status"] == "safe"],
                unsupported=Counter(r["reason"] for r in rows if r["status"] == "unsupported"),
                open_obligations={r["index"]: r["reason"] for r in rows if r["status"] == "inconclusive"},
                total_seconds=round(sum(r["wall_seconds"] for r in rows), 3),
                peak_bytes=max((r["peak_bytes"] for r in rows), default=None),
                max_verifier_bytes=max((r["verifier_peak_bytes"] for r in rows
                                        if "verifier_peak_bytes" in r), default=None))


def attempt(installation: Path, capture: Path, source: Path, stem: Path, row: dict,
            retained: dict | None) -> dict:
    model = row["model"]
    raw = (capture / stem.with_suffix(".stdout").name).read_bytes()
    require(digest(raw) == row["stdout_sha256"], "baseline changed during measurement")
    first = json.loads(raw)
    dump = installation / "proof-only" / "surface_ast_dump"
    exported = subprocess.run([dump, source.name], cwd=source.parent, capture_output=True,
                              env=dict(os.environ, VRAI_CAPTURE="1"))
    require(exported.returncode == 0, f"{source.name}: {exported.stderr[-512:].decode(errors='replace')}")
    surface = json.loads(exported.stdout)
    require(surface["entry"] == source.name and model in surface["models"], "wrong archived source")
    cli = installation / "spock"
    if retained is None:
        metrics = invoke(cli, source, model, stem)
    else:
        previous = retained[int(stem.name)]
        metrics = {k: previous[k] for k in ("exit", "command", "wall_seconds", "peak_bytes", "stdout_sha256")}
        require(previous["surface_sha256"] == digest(encode(surface))
                and previous["baseline_stdout_sha256"] == row["stdout_sha256"]
                and previous["entry"] == row["entry"] and previous["model"] == model,
                "different archived model or baseline")
    stdout = stem.with_suffix(".stdout").read_bytes()
    try:
        cmd = metrics["command"]
        require(len(cmd) == 6 and cmd[:2] == [str(cli), "check"]
                and Path(cmd[2]).parts[-len(Path(row["entry"]).parts):] == Path(row["entry"]).parts
                and cmd[3:] == ["--model", model, "--experimental-certify=inductive"],
                "changed induction invocation")
        require(metrics["stdout_sha256"] == digest(stdout), "changed induction stdout")
        result = assess(first, surface, stdout, metrics["exit"])
    except (ValueError, KeyError, TypeError, AttributeError, IndexError, OverflowError) as exc:
        result = dict(status="invalid_report", reason=str(exc))
    require(type(metrics["peak_bytes"]) is int and metrics["peak_bytes"] > 0
            and type(metrics["wall_seconds"]) in (float, int) and math.isfinite(metrics["wall_seconds"])
            and metrics["wall_seconds"] > 0, "invalid process measurements")
    return dict(index=int(stem.name), entry=row["entry"], model=model, baseline_reason=row["reason"],
                baseline_stdout_sha256=row["stdout_sha256"], surface_sha256=digest(encode(surface)),
                **metrics, **result)


def measure(installation: Path, capture: Path, out: Path, replay: Path | None = None) -> dict:
    require(not out.is_relative_to(capture) and (not replay or not out.is_relative_to(replay)),
            "keep the captures immutable")
    out.mkdir(mode=0o700)
    info, eligible = baseline(installation, capture, out)
    retained = None
    if replay:
        require(json.loads((replay / "inventory.json").read_bytes()) == info, "different measurement inputs")
        rows = [json.loads(line) for line in (replay / "results.jsonl").read_text().splitlines()]
        require([r["index"] for r in rows] == list(eligible), "incomplete retained attempts")
        retained = {r["index"]: r for r in rows}
    (out / "inventory.json").write_text(json.dumps(info, indent=2) + "\n")
    rows = []
    with TemporaryDirectory(dir="/private/tmp") as folder, (out / "results.jsonl").open("x") as log:
        archive = git("archive", info["source_revision"], "spock/specs", "spock/examples")
        subprocess.run(["tar", "-xf", "-"], input=archive, cwd=folder, check=True)
        for i, row in eligible.items():
            source = Path(folder) / "spock" / row["entry"]
            result = attempt(installation, capture, source, (replay or out) / f"{i:02}", row, retained)
            rows.append(result)
            print(json.dumps(result), file=log, flush=True)
            print(i, row["entry"], row["model"], result["status"], result.get("reason", ""),
                  result["wall_seconds"], result["peak_bytes"], flush=True)
    totals = tally(info, rows)
    (out / "summary.json").write_text(json.dumps(totals, indent=2) + "\n")
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installation", type=Path)
    parser.add_argument("capture", type=Path, help="completed 42-case automatic run")
    parser.add_argument("out", type=Path, help="fresh sibling directory")
    parser.add_argument("--rescore", type=Path, help="read this induction run without invoking spock")
    args = parser.parse_args()
    totals = measure(args.installation.resolve(), args.capture.resolve(), args.out.resolve(),
                     args.rescore.resolve() if args.rescore else None)
    print(json.dumps(totals))
    raise SystemExit(1 if totals["infrastructure"] else 0)

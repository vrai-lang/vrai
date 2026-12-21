"""Run every identity of one inventory down every path, then score the retained output.

    run.py run INVENTORY INSTALL OUT [KEY ...]   attempts, sequentially; resumes in OUT
    run.py score OUT ROWS                         rows from the retained attempts

INSTALL is an experimental-driver-install directory. `run` extracts the inventory's revision
with `git archive`, checks every graph file's bytes against the inventory, and appends one
attempt per identity and path to OUT/attempts.jsonl with the process exit, wall time, peak
RSS and the digest of the stdout it keeps beside it. Paths run one at a time: Rust, then
proof-only certification, whose every Lean leaf runs under the installation's guard. The
engine-bound path is recorded as unavailable when the installation has no certified-run
tools. `score` reads only retained output, so it can be repeated without running anything.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import io
import platform
import re
import signal
import subprocess
import sys
import tarfile
import time
from typing import Any

from inventory import CORPUS, Identity, Inventory, InventoryError, git, load, require, sha256
from rows import ANSWERS, MANDATORY, Outcome, Row, RowError, RunPath, Stage, Status, Verdict
from strict import Contract, parse as parse_report, score_strict

HERE = Path(__file__).resolve().parent
READER = HERE / "proof_only_v2"
sys.path.insert(0, str(READER))
from driver_report import report_for  # noqa: E402  (the archived report contract)

# Budgets. A stop at any of them is resource_exhausted, never an answer.
RUST_WALL = 600  # seconds for one ordinary check
RUST_MAX_DISTINCT = 5_000_000
CERTIFY_WALL = 3600  # a backstop above the driver's own per-leaf guard and retry budget
POLL = 0.2
CERTIFIED_RUN_TOOLS = ("ast_dump", "certified-check", "build.txt")


@dataclass(frozen=True)
class Attempt:
    identity: str
    path: str
    command: list[str]
    exit: int | None  # None: not started (unavailable) or killed at the wall budget
    timed_out: bool
    wall: float
    peak_bytes: int
    stdout_sha256: str
    stdout: str  # file name in OUT/output
    detail: str


def run_one(command: list[str], wall: float, out: Path, stem: str) -> tuple[int | None, bool, float, int]:
    """Exit, timed out, wall seconds and peak RSS bytes of one process tree's leader."""
    with (out / f"{stem}.stdout").open("wb") as so, (out / f"{stem}.stderr").open("wb") as se:
        start = time.monotonic()
        proc = subprocess.Popen(command, stdout=so, stderr=se, start_new_session=True)
        deadline = start + wall
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() > deadline:
                os.killpg(proc.pid, signal.SIGKILL)
                pid, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = -9
                return None, True, time.monotonic() - start, maxrss(usage)
            time.sleep(POLL)
    code = os.waitstatus_to_exitcode(status)
    proc.returncode = code
    return code, False, time.monotonic() - start, maxrss(usage)


def maxrss(usage: Any) -> int:
    # macOS reports bytes, Linux KiB.
    return usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024


def extract(inv: Inventory, src: Path) -> Path:
    src.mkdir()
    with tarfile.open(fileobj=io.BytesIO(git("archive", inv.revision, *CORPUS))) as archive:
        archive.extractall(src, filter="data")
    root = src / "spock"
    for identity in inv.identities:
        check_sources(root, identity)
    return root


def check_sources(root: Path, identity: Identity) -> None:
    for f in identity.graph:
        require(sha256((root / f.path).read_bytes()) == f.sha256,
                f"{identity.key}: {f.path} differs from the inventory")


def manifest(inv: Inventory, install: Path) -> dict[str, Any]:
    tools = install / "proof-only"
    pins = json.loads(subprocess.run([str(tools / "python"), "-I", "-B", "driver.py", "pins"], cwd=tools,
                                     capture_output=True, text=True, check=True).stdout)
    runner = Path((tools / "runner").read_text().strip())
    return {
        "snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": inv.digest(),
        "identities": len(inv.identities), "paths": [p.value for p in RunPath],
        "driver_pins": pins, "spock_sha256": sha256((install / "spock").read_bytes()),
        "exporter_sha256": sha256((tools / "surface_ast_dump").read_bytes()),
        "driver_sha256": sha256((tools / "driver.py").read_bytes()),
        "report_reader_sha256": sha256((READER / "driver_report.py").read_bytes()),
        "python": os.path.realpath(tools / "python"), "runner": str(runner),
        "runner_sha256": sha256(runner.read_bytes()),
        "harness_revision": git("rev-parse", "HEAD").decode().strip(),
        "harness_sha256": {name: sha256((HERE / name).read_bytes()) for name in
                           ("inventory.py", "rows.py", "run.py", "strict.py", "proof_only_v2/driver.py")},
        "host": {"system": platform.system(), "machine": platform.machine(), "release": platform.release()},
        "budgets": {"rust_wall_s": RUST_WALL, "rust_max_distinct": RUST_MAX_DISTINCT, "rust_workers": 1,
                    "certify_wall_s": CERTIFY_WALL, "certify_strategy": "auto",
                    "certify_limits": "the driver's: 1,024 states, one Lean thread, 16 GiB guard"},
    }


def certified_run_missing(install: Path) -> list[str]:
    return [t for t in CERTIFIED_RUN_TOOLS if not (install / t).exists()]


def attempts(inv: Inventory, install: Path, out: Path, only: set[str]) -> None:
    out.mkdir(mode=0o700, exist_ok=True)
    meta = manifest(inv, install)
    stored = out / "manifest.json"
    if stored.exists():
        require(json.loads(stored.read_text()) == meta, "OUT holds a run with another manifest")
    else:
        stored.write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n")
    root = extract(inv, out / "src") if not (out / "src").exists() else out / "src" / "spock"
    output = out / "output"
    output.mkdir(exist_ok=True)
    log = out / "attempts.jsonl"
    done = {(a["identity"], a["path"]) for a in read_attempts(out)}
    spock = str(install / "spock")
    missing = certified_run_missing(install)
    selected = [i for i in inv.identities if not only or i.key in only]
    require(not only or len(selected) == len(only), "an identity to run is not in the inventory")
    with log.open("a") as stream:
        for index, identity in enumerate(selected, 1):
            check_sources(root, identity)
            entry = str(root / identity.entry)
            commands = {
                RunPath.RUST: ([spock, "check", "--json", "--no-cache", "--ignore-expect", "--workers", "1",
                                "--max-distinct", str(RUST_MAX_DISTINCT), "--model", identity.model, entry],
                               RUST_WALL),
                RunPath.CERTIFIED_RUN: ([spock, "check", "--experimental-certified-run",
                                         "--experimental-require-certification", entry,
                                         "--model", identity.model], CERTIFY_WALL),
                RunPath.CERTIFY: ([spock, "check", entry, "--model", identity.model, "--experimental-certify"],
                                  CERTIFY_WALL),
            }
            for path, (command, wall) in commands.items():
                if (identity.key, path.value) in done:
                    continue
                stem = f"{inv.identities.index(identity):03}-{path.value}"
                if path is RunPath.CERTIFIED_RUN and missing:
                    attempt = Attempt(identity.key, path.value, command, None, False, 0.0, 0, "", "",
                                      f"installation lacks {', '.join(missing)}")
                else:
                    code, timed_out, seconds, peak = run_one(command, wall, output, stem)
                    data = (output / f"{stem}.stdout").read_bytes()
                    attempt = Attempt(identity.key, path.value, command, code, timed_out, round(seconds, 3),
                                      peak, sha256(data), f"{stem}.stdout", "")
                print(json.dumps(attempt.__dict__, sort_keys=True), file=stream, flush=True)
                print(f"[{index}/{len(selected)}] {identity.key} {path.value} exit {attempt.exit} "
                      f"{attempt.wall:.1f}s", flush=True)


def read_attempts(out: Path) -> list[dict[str, Any]]:
    log = out / "attempts.jsonl"
    return [json.loads(line) for line in log.read_text().splitlines() if line.strip()] if log.exists() else []


# --- scoring -------------------------------------------------------------------------------


def request_index(identity: Identity) -> dict[tuple[str, str], list[str]]:
    """(setting key, item text) to the request identities carrying it, in order."""
    index: dict[tuple[str, str], list[str]] = {}
    for request in identity.requests:
        key, rest = request.split("[", 1)
        index.setdefault((key, rest.split("]:", 1)[1]), []).append(request)
    return index


RUST_KINDS = {"invariant": ("invariants", "inductive"), "step_property": ("step_properties",),
              "property": ("properties",), "assumption": ("assumptions",)}


def rust_exit(report: dict[str, Any]) -> int | None:
    """Raw --ignore-expect exits from Outcome and ProveOutcome, independent of the verdict."""
    outcome = report["outcome"]
    kind = outcome["kind"]
    if "obligations" in report:
        if kind == "failed":
            failures = {f["kind"] for f in report["failures"]}
            if not failures:
                return None
            if failures & {"vacuity", "init_nonempty"}:
                return 10
            return 13 if failures <= {"init_property", "step_property"} else 12
        return {"proved": 0, "unknown": 15, "error": 150}.get(kind)
    if kind == "error":
        return 20 if outcome.get("cause") == "budget" else 150
    return {"ok": 0, "assumption": 10, "deadlock": 11, "invariant": 12,
            "step_property": 13, "property": 13}.get(kind)


def score_rust(identity: Identity, a: dict[str, Any], stdout: bytes) -> tuple[Outcome, Verdict | None, str | None,
                                                                             dict[str, Status], str]:
    requests = {r: Status.OPEN for r in identity.requests}
    if a["timed_out"]:
        return Outcome.RESOURCE_EXHAUSTED, None, None, requests, f"over {RUST_WALL} s"
    if not stdout.strip() and a["exit"] == 2:
        return Outcome.LOAD_FAILURE, None, None, requests, f"no report, exit {a['exit']}"
    try:
        # A single selected model produces one JSON object. Reject concatenation,
        # duplicate keys and contradictory process status before interpreting it.
        report = parse_report(stdout)
        if report["model"] != identity.model or type(a["exit"]) is not int or rust_exit(report) != a["exit"]:
            raise Contract("model or exit mismatch")
    except (Contract, KeyError, TypeError, AttributeError):
        return Outcome.VERIFIER_FAILURE, None, None, requests, f"invalid Rust evidence, exit {a['exit']}"
    o = report["outcome"]
    kind = o["kind"]
    index = request_index(identity)
    if "obligations" in report:
        # `spock check` proved an unbounded model by induction instead of searching it.
        if kind == "proved":
            kind = "ok"
        elif kind in ("failed", "unknown"):
            reachable = [f for f in report.get("failures", []) if (f.get("reachability") or {}).get("kind") == "reachable"]
            require(not reachable, f"{identity.key}: a reachable proof failure is not scored yet")
            return Outcome.OPEN_OBLIGATION, None, None, requests, \
                f"proof {kind}: {report.get('failed')} failed, {report.get('unknown')} unknown " \
                f"of {report.get('obligations')} obligations, no reachable witness"
    if kind == "ok":
        # The engine ignores `rankings` and checks `inductive` only when it proves the model.
        ignored = {"rankings"} if "obligations" in report else {"inductive", "rankings"}
        statuses = {r: Status.NOT_CHECKED if r.split("[", 1)[0] in ignored else Status.ESTABLISHED
                    for r in identity.requests}
        for entry in report.get("unchecked", []):
            if entry.startswith("refines "):
                # A refinement's unchecked part reads `refines SPEC via MAP: fairness`.
                keys, item = ("refines",), entry.removeprefix("refines ").split(": ", 1)[0]
            else:
                keys, item = tuple(key for key, _ in index), entry
            names = [n for key in keys for n in index.get((key, item), [])]
            require(names, f"{identity.key}: Rust left {entry!r} unchecked, which is not a request")
            statuses.update({n: Status.NOT_CHECKED for n in names})
        return Outcome.ORDINARY_RUST, Verdict.SAFE, None, statuses, f"{report.get('distinct')} states"
    if kind in RUST_KINDS:
        name = o["name"]
        hits = [r for key in RUST_KINDS[kind] for r in index.get((key, name), [])]
        if kind == "step_property" and name.startswith("refines "):
            hits = index.get(("refines", name.removeprefix("refines ")), [])
        if not hits:
            require(kind == "invariant", f"{identity.key}: Rust violated {kind} {name}, which is not a request")
            failing = f"{MANDATORY}typing:{name}"
        else:
            failing = hits[0]
            requests[failing] = Status.REFUTED
        return Outcome.ORDINARY_RUST, Verdict.VIOLATION, failing, requests, ""
    if kind == "deadlock":
        return Outcome.ORDINARY_RUST, Verdict.VIOLATION, f"{MANDATORY}deadlock", requests, ""
    require(kind == "error", f"{identity.key}: unknown Rust outcome {kind}")
    cause, message = o.get("cause"), o.get("message", "")
    if cause == "empty_init":
        return Outcome.ORDINARY_RUST, Verdict.VIOLATION, f"{MANDATORY}initialization", requests, message
    if cause == "undefined" or (cause == "limit" and "overflow" in message):
        return Outcome.ORDINARY_RUST, Verdict.VIOLATION, f"{MANDATORY}fault", requests, message
    if cause in ("limit", "budget"):
        return Outcome.RESOURCE_EXHAUSTED, None, None, requests, message
    return Outcome.LOAD_FAILURE, None, None, requests, f"{cause}: {message}"


CLAIM_KEYS = {"invariant": "invariants", "step_property": "step_properties", "temporal": "properties",
              "assumption": "assumptions"}
CLAIM_STATUS = {"established": Status.ESTABLISHED, "refuted": Status.REFUTED, "unsupported": Status.REFUSED,
                "unchecked": Status.OPEN}
GUARD_STOP = re.compile(r'"stop_reason":\s*"(wall time|CPU limit reached|RSS limit|pressure or swap growth)')


def score_certify(identity: Identity, a: dict[str, Any], stdout: bytes) -> tuple[Outcome, Verdict | None, str | None,
                                                                                dict[str, Status], str, list[Stage]]:
    requests = {r: Status.NOT_CHECKED for r in identity.requests}
    if a["timed_out"]:
        return Outcome.RESOURCE_EXHAUSTED, None, None, {r: Status.OPEN for r in requests}, \
            f"over {CERTIFY_WALL} s", []
    code = a["exit"]
    try:
        result = report_for(stdout, code, Path(identity.entry).name, identity.model, "auto")
    except (ValueError, KeyError, TypeError) as error:
        return Outcome.VERIFIER_FAILURE, None, None, requests, f"report contract, exit {code}: {error}", []
    stages = [Stage(v["phase"], float(v["wall"]), int(v["peak_bytes"])) for v in result.get("verification", [])]
    if code == 150:
        error = result.get("error") or ""
        if GUARD_STOP.search(error):
            return Outcome.RESOURCE_EXHAUSTED, None, None, requests, error[:300], stages
        if "the model did not load" in error:
            return Outcome.LOAD_FAILURE, None, None, requests, error[:300], stages
        return Outcome.VERIFIER_FAILURE, None, None, requests, error[:300], stages
    report = result["evidence"]
    for claim in report["claims"]:
        key = claim["subject"]["key"]
        name = CLAIM_KEYS.get(key["kind"])
        require(name is not None, f"{identity.key}: unknown claim kind {key['kind']}")
        request = f"{name}[{key['occurrence']}]:{key['name']}"
        if request not in requests:
            # Temporal occurrences count source sites, not positions in `properties`: key by name.
            named = [r for r in requests if r.startswith(f"{name}[") and r.endswith(f"]:{key['name']}")]
            require(len(named) == 1, f"{identity.key}: claim {request} is not an inventory request")
            request, = named
        requests[request] = CLAIM_STATUS.get(claim["status"], Status.OPEN)
    # The driver checks assumptions together, as one mandatory subject.
    for check in report["mandatory"]:
        if check["subject"] == "assumptions":
            requests.update({r: CLAIM_STATUS.get(check["status"], Status.OPEN)
                             for r in requests if r.startswith("assumptions[")})
    conclusion = report["conclusion"]
    status = conclusion["status"]
    bound = report.get("engine") not in (None, "not_run")
    answer = Outcome.ENGINE_CERTIFICATE if bound else Outcome.PROOF_ONLY
    detail = f"{result.get('strategy')}/{report.get('method')}, engine {report.get('engine')}"
    if code == 0:
        require(status == "safe", f"{identity.key}: exit 0 with conclusion {status}")
        return answer, Verdict.SAFE, None, requests, detail, stages
    if code == 1:
        refuted = [r for r, s in requests.items() if s is Status.REFUTED]
        failure = conclusion.get("failure")
        failing = refuted[0] if refuted else f"{MANDATORY}{json.dumps(failure, sort_keys=True)}"
        return answer, Verdict.VIOLATION, failing, requests, detail, stages
    require(code == 15, f"{identity.key}: driver exit {code}")
    reason = str(conclusion.get("reason") or conclusion.get("obligation") or "")
    if status == "unsupported":
        return Outcome.UNSUPPORTED, None, None, requests, reason[:300], stages
    capped = any(t.get("cap") for t in result.get("attempts", []))
    if capped or re.fullmatch(r"(initial frontier exceeds|more than) [0-9]+ states", reason):
        return Outcome.RESOURCE_EXHAUSTED, None, None, requests, reason[:300], stages
    return Outcome.OPEN_OBLIGATION, None, None, requests, reason[:300], stages


def score(out: Path, rows_path: Path) -> None:
    meta = json.loads((out / "manifest.json").read_text())
    inv = load_inventory(meta)
    by_key = {i.key: i for i in inv.identities}
    rows = []
    for a in read_attempts(out):
        identity = by_key[a["identity"]]
        path = RunPath(a["path"])
        stdout = (out / "output" / a["stdout"]).read_bytes() if a["stdout"] else b""
        require(not a["stdout"] or hashlib.sha256(stdout).hexdigest() == a["stdout_sha256"],
                f"{identity.key} {path.value}: retained stdout changed")
        cli = [Stage(f"{path.value}_process", a["wall"], a["peak_bytes"])] if a["exit"] is not None or a["timed_out"] else []
        if path is RunPath.CERTIFIED_RUN and a["exit"] is None and not a["timed_out"]:
            outcome, verdict, failing, requests, detail, stages = (
                Outcome.UNAVAILABLE, None, None, {r: Status.UNRUN for r in identity.requests}, a["detail"], [])
        elif path is RunPath.CERTIFIED_RUN:
            # The strict consumer's own contract: the proof-only reader requires engine == not_run.
            strict = score_strict(identity.requests, identity.entry, identity.model, a["exit"], a["timed_out"],
                                  stdout, CERTIFY_WALL, meta.get("strict_pins"), meta.get("strict_flavor", "b3"),
                                  graph=identity.graph)
            outcome, verdict, failing, requests, detail, stages = (
                strict.outcome, strict.verdict, strict.failing, strict.requests, strict.detail, [])
        elif path is RunPath.RUST:
            outcome, verdict, failing, requests, detail = score_rust(identity, a, stdout)
            stages = []
        else:
            outcome, verdict, failing, requests, detail, stages = score_certify(identity, a, stdout)
            held = [r for r, s in requests.items() if s is Status.ESTABLISHED]
            if outcome not in ANSWERS and held:
                # A claim the driver marks established inside an incomplete conclusion stays open.
                requests.update({r: Status.OPEN for r in held})
                detail = f"{detail} ({len(held)} claims established within an incomplete conclusion)"
        rows.append(Row(inv.snapshot, inv.revision, inv.digest(), identity.key, identity.source_sha256, path,
                        outcome, verdict, failing, requests, tuple(cli + stages), detail))
    require(not rows_path.exists(), f"{rows_path} exists")
    rows_path.write_text("".join(json.dumps(r.to_json(), sort_keys=True) + "\n" for r in rows))
    print(f"{len(rows)} rows from {out}")


def load_inventory(meta: dict[str, Any]) -> Inventory:
    path = HERE / "snapshots" / f"{meta['snapshot']}.json"
    inv = load(path)
    require(inv.digest() == meta["inventory_sha256"], f"{path} is not the inventory this run used")
    return inv


def main(argv: list[str]) -> None:
    if argv[:1] == ["run"] and len(argv) >= 4:
        attempts(load(Path(argv[1])), Path(argv[2]).resolve(), Path(argv[3]), set(argv[4:]))
    elif argv[:1] == ["score"] and len(argv) == 3:
        score(Path(argv[1]), Path(argv[2]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    if sys.version_info < (3, 12):
        sys.exit("needs Python 3.12 or later (tarfile data filter); set PYTHON")
    try:
        main(sys.argv[1:])
    except (InventoryError, RowError) as error:
        sys.exit(f"run: {error}")

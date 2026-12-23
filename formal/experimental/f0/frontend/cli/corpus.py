"""Black-box CLI measurements. Only this test harness reads expected outcomes."""
from collections import Counter
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from math import ceil
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import perf_counter_ns

import check

ROOT = check.HERE.parents[4]
BINARY = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
WORKERS = int(sys.argv[3])
Key = tuple[str, str]


def ledger(path: str) -> dict[Key, dict[str, str]]:
    with (check.HERE.parent / path).open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    indexed = {(r["entry"], r["model"]): r for r in rows}
    assert len(indexed) == len(rows), "duplicate identity"
    return indexed


ALL = ledger("census/unified/unified.tsv")
EXPECTED = ledger("review/outcomes.tsv")
COVERAGE = ledger("census/unified/coverage.tsv")


def invoke(key: Key, home: Path, mode: str) -> dict:
    entry, model = key
    cmd = [BINARY, "check", entry, "--model", model,
           "--experimental-source-certificate", "--experimental-allow-projection"]
    start = perf_counter_ns()
    proc = subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, HOME=str(home)),
                          capture_output=True, timeout=600)
    ms = (perf_counter_ns() - start) // 1_000_000
    assert not proc.stderr, (key, proc.stderr[:500])
    record = json.loads(proc.stdout)
    result = record.pop("result")
    assert record == dict(experimental=True, unsigned=True, model=model)
    status = result["status"]
    assert proc.returncode == {"verified-full": 0, "verified-projected": 0,
                               "refuted": 1, "unverified": 15}[status]
    if status == "unverified":
        assert result["reason"] and set(result) == {"status", "scope", "reason"}
    else:
        assert result["engine"] in ("finite", "induction")
    row = dict(entry=entry, model=model, ms=ms, result=result)
    print(mode, entry, model, ms, status, result.get("reason", ""), flush=True)
    return row


def cold(key: Key) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        row = invoke(key, home, "cold")
        assert not list(home.rglob("verified.json"))
        return row


def batch(name: str, keys: Iterable[Key], run: Callable[[Key], dict], workers: int) -> None:
    with ThreadPoolExecutor(workers) as pool, (OUT / (name + ".jsonl")).open("x") as stream:
        for row in pool.map(run, keys):
            print(json.dumps(row), file=stream, flush=True)


def parity(key: Key, result: dict) -> None:
    expected = EXPECTED[key]
    status = "refuted" if expected["outcome"] == "violation" else "verified-" + expected["scope"]
    assert result["status"] == status, (key, status, result)
    if status == "refuted":
        assert result["failure"] == json.loads(expected["diagnosis"]), (key, result)
        assert result["states"] == int(expected["states"]), (key, result)
    scope = result.get("scope", {"omitted": [], "pending": []})
    assert bool(scope["omitted"]) == (expected["scope"] == "projected"), (key, scope)
    # Compare ordered settings and every refinement path, including repeated positions.
    omitted, pending = [], []
    if expected["omissions"] != "-":
        for item in expected["omissions"].split(","):
            setting, _, paths = item.partition(":")
            name, pos = setting.split("@")
            pair = [name, int(pos)]
            if name == "refines":
                target, mapping = re.split(r"(?<!:):(?!:)", paths)
                pending.append([int(pos), target.split("::"), mapping.split("::")])
                if pair in omitted:
                    continue
            omitted.append(pair)
    assert scope == dict(omitted=omitted, pending=pending), (key, scope, expected)


def read_run(mode: str, keys: set[Key]) -> dict[Key, dict]:
    rows = [json.loads(line) for line in (OUT / (mode + ".jsonl")).read_text().splitlines()]
    runs = {(r["entry"], r["model"]): r for r in rows}
    assert len(rows) == len(runs) and runs.keys() == keys, mode
    if mode != "other":
        for key, row in runs.items():
            parity(key, row["result"])
        times = sorted(row["ms"] for row in rows)
        print(mode, len(times), "p50/p95 ms", [times[ceil(p * len(times)) - 1] for p in (.50, .95)])
    return runs


def report() -> None:
    # Check the profile read-only. The CLI itself has no ledger dependency.
    pins = json.loads((check.HERE.parent / "review/pins.json").read_text())
    library = {p.resolve() for p in check.SOURCES.values()}
    for name, digest in pins["inputs"].items():
        source = ROOT / name
        assert source in library and check.digest(source) == digest, name
    for name, digest in pins["frozen"].items():
        assert check.digest(ROOT / "formal/experimental/b0dep/b0-v1-source" / name) == digest, name
    cold_runs = read_run("cold", set(EXPECTED))
    warm = read_run("warm", set(EXPECTED))
    runs = warm | read_run("other", ALL.keys() - EXPECTED.keys())
    for key in EXPECTED:
        assert runs[key]["result"] == cold_runs[key]["result"], key
    # The CLI has neither more nor fewer conclusions than the kernel census.
    known = {"verified-full": "safe", "verified-projected": "safe", "refuted": "violation", "unverified": "-"}
    for key, row in runs.items():
        assert known[row["result"]["status"]] == COVERAGE[key]["distinct_canonical_outcome"], key
    counts, reasons = Counter(), Counter()
    with (OUT / "corpus.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "status", "engine", "omitted", "pending",
                         "failure", "states", "reason", "warm_ms", "cold_ms"])
        for key in ALL:
            row = runs[key]
            result = row["result"]
            counts[result["status"]] += 1
            if result.get("reason"):
                reasons[result["reason"]] += 1
            scope = result.get("scope") or {}
            available = result["status"] != "unverified" or bool(scope)
            writer.writerow([*key, result["status"], result.get("engine", "-"),
                             json.dumps(scope.get("omitted", [])) if available else "-",
                             json.dumps(scope.get("pending", [])) if available else "-",
                             json.dumps(result.get("failure")), result.get("states", "-"),
                             result.get("reason", "-"), row["ms"], cold_runs.get(key, {}).get("ms", "-")])
    print(counts, reasons)


def main(mode: str) -> None:
    if not __debug__:
        sys.exit("corpus checks require assertions")
    assert len(ALL) == 294 and len(EXPECTED) == 47 and EXPECTED.keys() <= ALL.keys() == COVERAGE.keys()
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    os.environ.pop("SPOCK_SOURCE_TIMEOUT_MS", None)
    OUT.mkdir(parents=True, exist_ok=True)
    if mode == "cold":
        # Spread related models across batches instead of running a whole
        # family of memory-intensive replays at the same time.
        keys = list(EXPECTED)
        order = [key for i in range(WORKERS) for key in keys[i::WORKERS]]
        batch("cold", order, cold, WORKERS)
    elif mode in ("warm", "other"):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp)
            os.environ["HOME"] = tmp
            check.library(check.compiler())
            if mode == "warm":
                batch(mode, EXPECTED, lambda key: invoke(key, home, mode), 1)
            else:
                other = [key for key in ALL if key not in EXPECTED]
                batch(mode, other, lambda key: invoke(key, home, mode), WORKERS)
            assert not list(home.rglob("verified.json"))
    elif mode == "report":
        report()
    else:
        raise ValueError(mode)


if __name__ == "__main__":
    main(sys.argv[4])

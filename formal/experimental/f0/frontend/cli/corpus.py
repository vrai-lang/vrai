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
import runpy
import subprocess
import sys
import tempfile
from time import perf_counter_ns

import check

judge = runpy.run_path(str(check.HERE.parent / "v11/differential.py"))["judge"]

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
CURRENT = ledger("v11/v11_coverage.tsv")
CONSTRAINED = ledger("constraints/constraints.tsv")
EXIT = {"verified-full": 0, "verified-full-constrained": 0, "verified-projected": 0,
        "refuted": 1, "unverified": 15}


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
    assert proc.returncode == EXIT[status]
    if status == "unverified":
        assert result["reason"] and set(result) == {"status", "scope", "reason"}
    else:
        assert (result["engine"], result["semantics"]) in (
            ("finite", "v1.1"), ("finite", "constrained-finite/1"), ("induction", "v1.0.1"))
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


def settings(text: str) -> tuple[list[list], list[list]]:
    """Read `properties@4,refines@3:target:map`. The ledgers list refinements last, and the CLI
    lists every setting once by position, with the paths of each request in `pending`."""
    omitted, pending = set(), []
    for item in text.split(",") if text != "-" else []:
        setting, _, paths = item.partition(":")
        name, pos = setting.split("@")
        omitted.add((int(pos), name))
        if name == "refines":
            target, mapping = re.split(r"(?<!:):(?!:)", paths)
            pending.append([int(pos), target.split("::"), mapping.split("::")])
    return [[name, pos] for pos, name in sorted(omitted)], pending


def expected(key: Key) -> dict | None:
    """What the proof ledgers conclude: status, omitted settings, constraints, failure, states."""
    row, held = CURRENT[key], CONSTRAINED.get(key)
    if row["outcome"] in ("safe", "violation"):
        failure = None
        if row["outcome"] == "violation":
            kind, _, slot = row["failure"].partition(":")
            assert kind == "false", row
            failure = {"predicateFalse": {"slot": int(slot)}}
        omitted, pending = settings(row["exclusions"])
        found = dict(scope=row["scope"], omitted=omitted, constraints=[], pending=pending)
    elif held and held["outcome"] != "none":
        failure = json.loads(held["failure"]) if held["outcome"] == "Violation" else None
        found = dict(scope=held["scope"].lower(), omitted=settings(held["omitted"])[0],
                     constraints=settings(held["constraints"])[0], pending=[])
        row = held
    else:
        return None
    full = "verified-full-constrained" if found["constraints"] else "verified-full"
    status = "refuted" if failure else full if found["scope"] == "full" else "verified-projected"
    return dict(found, status=status, failure=failure, states=int(row["states"]))


def refused(result: dict) -> bool:
    return result["status"] == "unverified" and result["reason"].startswith("engine refused: ")


def parity(key: Key, result: dict) -> None:
    """A conclusion must be the ledgers' conclusion. An identity may lack one."""
    if result["status"] == "unverified":
        return
    want = expected(key)
    assert want, ("conclusion unknown to the ledgers", key, result)
    assert result["status"] == want["status"], (key, want, result)
    if want["failure"]:
        assert (result["failure"], result["states"]) == (want["failure"], want["states"]), (key, result)
    scope = result.get("scope", {"omitted": [], "constraints": [], "pending": []})
    assert scope == {name: want[name] for name in scope}, (key, scope, want)


def stock(key: Key, result: dict) -> str:
    """Compare one result with the ordinary check by the same binary."""
    row = dict(entry=key[0], model=key[1], outcome="safe", states="0", exclusions="-")
    if refused(result):
        # The ordinary check must not have searched the model either.
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                              capture_output=True, timeout=60)
        answer = json.loads(proc.stdout)
        if "unbound" in result["reason"]:
            assert "obligations" in answer and "distinct" not in answer, (key, answer)
            return "engine cannot search it, SMT obligations only"
        assert answer["outcome"]["kind"] == "error" and proc.returncode, (key, answer)
        return "engine refuses"
    want = expected(key)
    row.update(states=str(want["states"]), outcome="violation" if want["failure"] else "safe",
               exclusions=",".join(f"{name}@{pos}" for name, pos in want["omitted"]) or "-")
    verdict, note = judge(row, BINARY)
    assert verdict.startswith("agrees"), (key, verdict, note)
    return verdict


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
    for name, digest in pins["inputs"].items():
        assert check.digest(ROOT / name) == digest, name
    for name, digest in pins["frozen"].items():
        assert check.digest(ROOT / "formal/experimental/b0dep/b0-v1-source" / name) == digest, name
    print(len(pins["inputs"]), "pinned inputs unchanged")
    cold_runs = read_run("cold", set(EXPECTED))
    warm = read_run("warm", set(EXPECTED))
    runs = warm | read_run("other", ALL.keys() - EXPECTED.keys())
    for key in EXPECTED:
        assert runs[key]["result"] == cold_runs[key]["result"], key
    for key, row in runs.items():
        parity(key, row["result"])
    # Everything v1.0.1 concluded still holds, unless `spock check` rejects the source.
    old = {key: row["distinct_canonical_outcome"] for key, row in COVERAGE.items()
           if row["distinct_canonical_outcome"] != "-"}
    lost = []
    for key, outcome in old.items():
        result = runs[key]["result"]
        if refused(result):
            lost.append("::".join(key))
        else:
            assert (result["status"] == "refuted") == (outcome == "violation"), (key, outcome, result)
            assert result["status"] != "unverified", (key, outcome, result)
    print(f"v1.0.1 outcomes kept {len(old) - len(lost)}/{len(old)}, engine refused {lost}")
    claimed = [key for key, row in runs.items() if row["result"]["status"] != "unverified"]
    with ThreadPoolExecutor(6) as pool:
        asked = claimed + [key for key, row in runs.items() if refused(row["result"])]
        print("ordinary check", Counter(pool.map(lambda key: stock(key, runs[key]["result"]), asked)))
    # Outcomes that a ledger has and the CLI does not.
    for key in ALL:
        if expected(key) and key not in claimed:
            print("no conclusion", *key, expected(key)["status"], runs[key]["result"]["reason"])
    counts, reasons = Counter(), Counter()
    with (OUT / "corpus.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "status", "engine", "semantics", "omitted", "constraints", "pending",
                         "failure", "states", "reason", "warm_ms", "cold_ms"])
        for key in ALL:
            row = runs[key]
            result = row["result"]
            counts[result["status"]] += 1
            if result.get("reason"):
                reasons[result["reason"].partition(":")[0]] += 1
            scope = result.get("scope") or {}
            available = result["status"] != "unverified" or bool(scope)
            writer.writerow([*key, result["status"], result.get("engine", "-"), result.get("semantics", "-"),
                             *(json.dumps(scope.get(k, [])) if available else "-"
                               for k in ("omitted", "constraints", "pending")),
                             json.dumps(result.get("failure")), result.get("states", "-"),
                             result.get("reason", "-"), row["ms"], cold_runs.get(key, {}).get("ms", "-")])
    print(len(claimed), "conclusions", counts, reasons)


def main(mode: str) -> None:
    if not __debug__:
        sys.exit("corpus checks require assertions")
    assert len(ALL) == 294 and len(EXPECTED) == 47 and EXPECTED.keys() <= ALL.keys() == COVERAGE.keys() == CURRENT.keys()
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

"""The CLI's run of all 294 identities as jobs of a hosted workflow (.github/workflows/f0-baseline.yml), held to coverage.tsv.

    python3 -B hosted.py plan                          the shards for the items in the environment variable RUN
    python3 -B hosted.py times RUN_ID                 refresh scheduling costs from a complete baseline
    python3 -B hosted.py cap DIR                       an `elan` and a `lean` that hold every Lean process to the cap,
                                                       and run those at the cap one at a time
    python3 -B hosted.py library HOME                  build the proof library (and the writer) under HOME
    python3 -B hosted.py shard BINARY HOME OUT I       run share I, one model after the other
    python3 -B hosted.py summary FOUND OUT             join the shards under FOUND and compare them with coverage.tsv
    python3 -B hosted.py record FOUND                  write cli/corpus.tsv and claims.jsonl from a whole baseline

The rows are run and judged by cli/corpus.py, and their columns of the ledger are computed by merge.py. RUN is
`baseline`, `baseline quick` (partial), or `baseline` and some file::model names for a trial.
"""
import csv
import json
from math import ceil
import os
import re
import resource
import runpy
import shlex
import shutil
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path
from typing import Any

import hosted_times

# cli/corpus.py judges a claim with assertions, and refuses to run without them. Loading it as a module skips that.
if not __debug__:
    sys.exit("hosted checks require assertions: run without -O and PYTHONOPTIMIZE")

HERE = Path(__file__).resolve().parent
CLI = HERE.parent / "cli"
merge = runpy.run_path(str(HERE / "merge.py"))
Key = tuple[str, str]

# The cap of the symbolic proofs: for each Lean process, and for the peak of every process of a row.
LIMIT_MB = runpy.run_path(str(HERE.parent / "v11_sym/slots.py"))["MEMORY"]
# A proof from a proposal stops at 600 CPU seconds (`PROOF_SECONDS` of `cli/check.py`). One that comes near may end
# otherwise on a busier runner, so the summary names it.
NEAR_SECONDS = 450
# The same for the search of the proposer, which stops at 120 CPU seconds (`cli/induction.py`). The figure is of its
# whole process.
NEAR_DISCOVERY = 90
# The digest of the proposer's policy in this tree, which every row has.
POLICY = runpy.run_path(str(HERE.parent / "v11_sym/auto/policy.py"))["DIGEST"]
SHARDS = 20  # leaves a third of the account's concurrent jobs to Gate
QUICK = "baseline quick"
SKIP = 30
NEW_MS = 35_000  # 30 seconds plus startup when corpus.tsv has no time
COLUMNS = ("entry model status ledger_cli cli_steps ledger_cli_steps cli_refines ledger_cli_refines states "
           "reason wall_ms added_s cpu_s peak_mb host_mb ordinary differs policy").split()


def head() -> str:
    """The commit of this tree."""
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()


def corpus(binary: Path, out: Path) -> dict[str, Any]:
    """cli/corpus.py as a module. It reads its paths from the command line when it is loaded."""
    kept, sys.argv = sys.argv, ["corpus.py", str(binary), str(out), "1"]
    sys.path.insert(0, str(CLI))
    try:
        return runpy.run_path(str(CLI / "corpus.py"))
    finally:
        sys.argv = kept
        sys.path.remove(str(CLI))


def ledger() -> dict[Key, dict[str, str]]:
    return merge["table"]("ledger/coverage.tsv")


def named(key: Key) -> str:
    return f"{Path(key[0]).stem}::{key[1]}"


def chosen(run: str) -> list[Key]:
    """The identities that RUN asks for, in the order of the ledger."""
    head, *items = run.replace(",", " ").split() or [""]
    if head != "baseline":
        raise SystemExit("use `baseline`, or `baseline` and file::model names")
    keys = list(ledger())
    if run == QUICK:
        times = hosted_times.read(keys)
        slow = set(sorted(keys, key=lambda k: (-times[k], k))[:SKIP])
        return [k for k in keys if k not in slow]
    unknown = set(items) - {named(k) for k in keys}
    if unknown:
        raise SystemExit(f"not in coverage.tsv: {' '.join(sorted(unknown))}")
    return [k for k in keys if not items or named(k) in items]


def weights() -> dict[Key, int]:
    """Only bootstrap a new full measurement from warm times when the file is absent."""
    if hosted_times.TIMES.exists():
        return hosted_times.read(list(ledger()))
    return {k: int(r["warm_ms"]) + 5_000 for k, r in merge["table"]("cli/corpus.tsv").items() if r["warm_ms"].isdigit()}


def shares(keys: list[Key], n: int) -> list[list[Key]]:
    """Longest first, each to the share with the least work. Every job computes the same."""
    weight, loads, found = weights(), [0] * n, [[] for _ in range(n)]
    for key in sorted(keys, key=lambda k: (-weight.get(k, NEW_MS), k)):
        at = loads.index(min(loads))
        found[at].append(key)
        loads[at] += weight.get(key, NEW_MS)
    return found


# The `lean` of `cap`. The lock stays with the process that it becomes, and is free when that one ends.
WRAPPER = """import fcntl, os, re, signal, sys
args, capped = [], False
for a in sys.argv[1:]:
    found = re.fullmatch(r"-M([0-9]+)", a)
    if found and int(found[1]) >= LIMIT:
        a, capped = f"-M{LIMIT}", True
    args.append(a)
if capped:
    held = os.open(LOCK, os.O_CREAT | os.O_RDWR, 0o600)
    fcntl.flock(held, fcntl.LOCK_EX)
    os.set_inheritable(held, True)
signal.signal(signal.SIGPIPE, signal.SIG_DFL)  # Python ignores it, and the program would inherit that
os.execv(REAL, [REAL, *args])
"""


def cap(directory: Path, elan: str, lean: Path) -> None:
    """check.py fixes its own limits for Lean, starts several processes at once and finds the compiler with
    `elan which lean`. An `elan` earlier on the PATH answers with a `lean` that lowers every `-M` above the cap. A
    process at the cap waits until no other one runs: a standard runner has 16 GB, which is room for one."""
    directory.mkdir(parents=True)
    given = f"LIMIT, LOCK, REAL = {LIMIT_MB}, {str(directory / 'slot.lock')!r}, {str(lean)!r}\n"
    scripts = dict(
        elan=f'#!/bin/bash\nif [[ "$*" == "which lean" ]]; then echo {shlex.quote(str(directory / "lean"))}; exit; fi\n'
             f'exec {shlex.quote(elan)} "$@"\n',
        lean=f"#!{sys.executable} -I\n{given}{WRAPPER}")
    for name, text in scripts.items():
        (directory / name).write_text(text)
        (directory / name).chmod(0o755)
    # native.py looks for the C compiler beside the Lean that it is given.
    (directory / "leanc").symlink_to(lean.parent / "leanc")


def memory() -> dict[str, int]:
    """MB of this machine by the names of /proc/meminfo, or nothing where there is none."""
    path = Path("/proc/meminfo")
    lines = path.read_text().splitlines() if path.exists() else []
    return {x.split(":")[0]: int(x.split()[1]) >> 10 for x in lines}


def watched(command: list) -> tuple[int, int | None]:
    """Run a process, and sample how much of the machine's memory is in use until it ends. A measurement."""
    done, seen = threading.Event(), []

    def watch() -> None:
        while True:
            if found := memory():
                seen.append(found["MemTotal"] - found["MemAvailable"])
            if done.wait(1):
                return

    sampler = threading.Thread(target=watch)
    sampler.start()
    try:
        code = subprocess.run(command).returncode
    finally:
        done.set()
        sampler.join()
    return code, max(seen, default=None)


def at_home(home: Path) -> None:
    """The library cache is under HOME. elan stays where it is."""
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    home.mkdir(parents=True, exist_ok=True)
    os.environ["HOME"] = str(home)


def library(home: Path) -> None:
    at_home(home)
    check = runpy.run_path(str(CLI / "check.py"))
    lean = check["compiler"]()
    lib = check["library"](lean)
    for named in check["WRITERS"]:
        check["writer"](lean, lib, named)
    (home / "commit").write_text(head())


def row(binary: Path, out: Path, key: Key) -> dict[str, Any]:
    """One model, in a process of its own so that the peak and the CPU time are its own."""
    module = corpus(binary, out)
    # check.py writes a line here for each attempt that it makes, with its costs.
    log = out / f"attempts-{os.getpid()}.jsonl"
    os.environ["SPOCK_SOURCE_COSTS"] = str(log)
    found = module["invoke"](key, Path(os.environ["HOME"]), "hosted")
    found["attempts"] = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    found["peak_mb"] = round(used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10))
    found["cpu_s"] = round(used.ru_utime + used.ru_stime, 1)
    result = found["result"]
    found["ordinary"] = "not asked"
    if result["status"] != "unverified" or module["refused"](result):
        try:
            found["ordinary"] = module["stock"](key, result)
        except Exception as e:
            found["ordinary"] = f"FAILED {type(e).__name__}: {e}"[:500]
    return found


def shard(binary: Path, home: Path, out: Path, index: int) -> None:
    at_home(home)
    commit, built = head(), (home / "commit").read_text()
    if built != commit:
        raise SystemExit(f"the build is of {built} and this tree is {commit}")
    out.mkdir(parents=True)
    run = os.environ["RUN"]
    keys = shares(chosen(run), SHARDS)[index]
    prefix = "quick" if run == QUICK else "row"
    for at, key in enumerate(keys):
        place = out / f"{prefix}-{index}-{at}.json"
        started = time.monotonic()
        code, used = watched([sys.executable, "-B", __file__, "row", binary, out, *key, place])
        if code:
            found = dict(entry=key[0], model=key[1], error=f"the run ended with {code}")
        else:
            found = json.loads(place.read_text())
        if run == QUICK:
            found["partial"] = True
        place.write_text(json.dumps(found | dict(commit=commit, policy=POLICY) | ({} if used is None else dict(host_mb=used))))
        print(f"{at + 1}/{len(keys)} {named(key)} {time.monotonic() - started:.0f}s, {used} MB in use", flush=True)


def compared(module: dict[str, Any], key: Key, want: dict[str, str], run: dict[str, Any]) -> tuple[dict, list[str]]:
    """The row of this result, and what it does not share with the ledger."""
    record = dict.fromkeys(COLUMNS, "-")
    record.update(entry=key[0], model=key[1], ledger_cli=want["cli"], ledger_cli_steps=want["cli_steps"],
                  ledger_cli_refines=want["cli_refines"])
    record["host_mb"] = run.get("host_mb", "-")
    # The time of the attempt at a proof by induction, which is what it adds to the finite route.
    if tried := [line["wall_s"] for line in run.get("attempts", []) if "wall_s" in line]:
        record["added_s"] = round(sum(tried), 1)
    if "error" in run:
        record["status"] = "error"
        return record, [run["error"]]
    result = run["result"]
    cli = dict(zip(module["COLUMNS"], map(str, module["cells"](key, run, "-"))))
    record.update(status=cli["status"], states=cli["states"], reason=cli["reason"], wall_ms=run["ms"],
                  cpu_s=run["cpu_s"], peak_mb=run["peak_mb"], ordinary=run["ordinary"])
    if result["status"] == "verified-projected":
        for log in reversed(run.get("attempts") or []):
            if log and merge["matches_result"](log, result):
                record["reason"] = log.get("reason") or record["reason"]
                break
    wrong = []
    try:
        record["cli_steps"] = merge["steps_of"](cli)
        record["cli_refines"] = merge["refines_of"](key, cli, want["exclusions"])
        module["parity"](key, result)
    except (AssertionError, KeyError, ValueError, SystemExit) as e:
        wrong.append(f"contradicts the ledger: {type(e).__name__} {e}"[:300])
    for column, theirs in (("status", "ledger_cli"), ("cli_steps", "ledger_cli_steps"),
                           ("cli_refines", "ledger_cli_refines")):
        if record[column] != record[theirs]:
            wrong.append(f"{column} {record[theirs]} → {record[column]}")
    if run["ordinary"].startswith("FAILED"):
        wrong.append("the ordinary check disagrees")
    elif run["ordinary"] == "not asked" and (result["status"] != "unverified" or module["refused"](result)):
        wrong.append("the ordinary check was not asked")
    if run["peak_mb"] >= LIMIT_MB:
        wrong.append(f"a process used {run['peak_mb']} MB")
    return record, wrong


def candidate(run: dict[str, Any], commit: str) -> bool:
    """A full proof by induction from what the proposer found in the source: no constraint, nothing left out, and no
    invariant of the author. Only a `record:` job of f0-proofs.yml can show where it comes from. A row of another
    commit or policy, or one that failed or that the ordinary check did not agree to, is none."""
    ordinary = str(run.get("ordinary", "not asked"))
    if (run.get("commit") != commit or run.get("policy") != POLICY or "error" in run
            or ordinary == "not asked" or ordinary.startswith("FAILED")):
        return False
    result = run.get("result", {})
    return (result.get("status") == "verified-full" and result.get("engine") == "induction"
            and result.get("receipt", {}).get("invariants") == "proposed")


def full_rows(found: Path) -> list[Path]:
    if any(found.rglob("quick-*.json")):
        raise SystemExit("partial quick results cannot supply a baseline")
    return sorted(found.rglob("row-*.json"))


def summary(run: str, found: Path, out: Path) -> int:
    module, rows, bad, extra = corpus(Path("-"), out), [], [], []
    want, keys, commit = ledger(), chosen(run), head()
    runs: dict[Key, dict] = {}
    quick = run == QUICK
    paths = sorted(found.rglob("quick-*.json")) if quick else full_rows(found)
    for path in paths:
        one = json.loads(path.read_text())
        key = (one["entry"], one["model"])
        if one.get("partial", False) is not quick:
            bad.append(f"{named(key)}: wrong run type in {path.name}")
            extra.append(bad[-1])
            continue
        if key in runs or key not in keys:
            bad.append(f"{named(key)}: a result that was not asked for, or a second one in {path.name}")
            extra.append(bad[-1])
        runs.setdefault(key, one)
    for key in keys:
        one = runs.get(key)
        record, wrong = compared(module, key, want[key], one or dict(error="no result"))
        if one is not None and one.get("commit") != commit:
            wrong.append(f"a row of another commit, {one['commit']}" if one.get("commit") else "a row with no commit")
        if one is not None and one.get("policy") != POLICY:
            wrong.append(f"a row of another policy, {one['policy']}" if one.get("policy") else "a row with no policy")
        record["policy"] = (one or {}).get("policy") or "-"
        record["differs"] = "; ".join(wrong).replace("\t", " ").replace("\n", " ") or "-"
        rows.append(record)
        if wrong:
            bad.append(named(key))
    out.mkdir(parents=True)
    if quick:
        lines = ["## Partial quick run", "",
                 f"Commit {commit}. Policy of the proposer {POLICY}.", "",
                 "For feedback only. Ineligible for the full baseline, ledger or proof counts.", "",
                 f"Skipped the {SKIP} slowest requests by measured wall time", ""]
        lines += [f"- `{e}::{m}`" for e, m in want if (e, m) not in keys]
        lines += ["", "Comparison failed." if bad else "All selected results agree with the ledger."]
    else:
        lines = baseline_report(out, want, keys, commit, rows, runs)
    differing = [r for r in rows if r["differs"] != "-"]
    if differing:
        lines += ["", "| identity | hosted | ledger | reason | peak MB | differs |", "|---|---|---|---|---:|---|"]
        # A reason can have several lines, and a row of the table has one.
        lines += ["| " + " | ".join(" ".join(str(x).replace("|", "/").splitlines())[:200] for x in (
            named((r["entry"], r["model"])), r["status"], r["ledger_cli"], r["reason"], r["peak_mb"], r["differs"])) + " |"
            for r in differing]
    if extra:
        lines += [""] + [f"- {x}" for x in extra]
    text = "\n".join(lines) + "\n"
    (out / "summary.md").write_text(text)
    print(text)
    for x in bad:
        print(f"differs: {x}")
    return int(bool(bad))


def baseline_report(out: Path, want: dict, keys: list[Key], commit: str, rows: list[dict], runs: dict) -> list[str]:
    with (out / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, COLUMNS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    hosted, listed = Counter(r["status"] for r in rows), Counter(want[k]["cli"] for k in keys)
    title = "Baseline" if len(keys) == len(want) else "Trial, not the baseline"
    lines = [f"## {title}: {len(keys)} of {len(want)} identities of coverage.tsv", "",
             f"Commit {commit}. Policy of the proposer {POLICY}.", "",
             f"{sum(r['differs'] == '-' for r in rows)} as the ledger says, "
             f"{sum(r['differs'] != '-' for r in rows)} missing or different.", "",
             "| CLI status | hosted | coverage.tsv |", "|---|---:|---:|"]
    lines += [f"| {s} | {hosted[s]} | {listed[s]} |" for s in sorted(hosted.keys() | listed.keys())]
    measured = [r for r in rows if r["peak_mb"] != "-"]
    if measured:
        lines += ["", f"CPU {sum(r['cpu_s'] for r in measured) / 3600:.2f} h, time in rows "
                      f"{sum(r['wall_ms'] for r in measured) / 3_600_000:.2f} h, "
                      f"peak of one process {max(r['peak_mb'] for r in measured)} MB (cap {LIMIT_MB} MB)."]
    if used := [r["host_mb"] for r in rows if r["host_mb"] != "-"]:
        lines += [f"Most memory in use on a runner: {max(used)} MB."]
    if added := sorted(r["added_s"] for r in rows if r["added_s"] != "-"):
        lines += ["", f"Time added by the attempt at a proof by induction, for {len(added)} models: median "
                      f"{added[ceil(len(added) / 2) - 1]} s, p95 {added[ceil(len(added) * 95 / 100) - 1]} s, "
                      f"{sum(added) / 3600:.2f} h in all. `added_s` of results.tsv has each."]
    near = [(key, line) for key in keys for line in runs.get(key, {}).get("attempts", [])
            if line.get("proof_cpu_s", 0) > NEAR_SECONDS]
    lines += ["", f"Proofs from a proposal that used more than {NEAR_SECONDS} CPU seconds of their 600: {len(near)}."]
    lines += [f"- {named(key)}: {line['proof_cpu_s']:.0f} CPU s, {line['status']}" for key, line in near]
    searched = [(key, line) for key in keys for line in runs.get(key, {}).get("attempts", [])
                if line.get("discovery_cpu_s", 0) > NEAR_DISCOVERY]
    lines += ["", f"Searches of the proposer that used more than {NEAR_DISCOVERY} CPU seconds of their 120: "
                  f"{len(searched)}."]
    lines += [f"- {named(key)}: {line['discovery_cpu_s']:.0f} CPU s, {line['status']}" for key, line in searched]
    candidates = [f"record:{entry}::{model}" for entry, model in keys if candidate(runs.get((entry, model), {}), commit)]
    (out / "candidates.txt").write_text("".join(f"{x}\n" for x in candidates))
    lines += ["", f"Candidates, complete proofs by induction from the source alone: {len(candidates)}. They are not counted: "
                  "the form of no proof is checked here. `candidates.txt` has them as items of a `record:` run."]
    lines += [f"- {x}" for x in candidates]
    return lines


def record(found: Path) -> None:
    """Write corpus.tsv and claims.jsonl from a whole baseline: every identity once, run, and of one commit."""
    module, keys = corpus(Path("-"), Path("-")), list(ledger())
    runs = {}
    for path in full_rows(found):
        one = json.loads(path.read_text())
        key = (one["entry"], one["model"])
        if "partial" in one:
            raise SystemExit("partial quick results cannot update the ledger")
        if key in runs or key not in keys:
            raise SystemExit(f"a result that was not asked for, or a second one: {named(key)}")
        runs[key] = one
    if missing := [named(k) for k in keys if k not in runs or "error" in runs[k]]:
        raise SystemExit(f"no result for {' '.join(missing)}")
    commits = {run.get("commit", "") for run in runs.values()}
    if len(commits) != 1 or not re.fullmatch(r"[0-9a-f]{40}", next(iter(commits))):
        raise SystemExit(f"the rows are not of one commit: {sorted(commits)}")
    with (CLI / "corpus.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(module["COLUMNS"])
        writer.writerows(module["cells"](key, runs[key], "-") for key in keys)
    listed = merge["hinted"](next(iter(commits)))
    claims = {key: merge["claim"](key, run, run["commit"], listed) for key, run in runs.items()
              if run["result"]["status"] != "unverified"}
    merge["write_claims"](claims, keys)
    merge["write_attempts"]([row for key in keys for row in merge["attempts_of"](
        key, runs[key], key in listed, module)])


def main() -> None:
    command, *args = sys.argv[1:]
    if command == "times":
        hosted_times.refresh(int(args[0]), list(ledger()))
    elif command == "plan":
        keys = chosen(os.environ["RUN"])  # from the workflow's input, so not from a shell line
        print("artifact=f0-quick" if os.environ["RUN"] == QUICK else "artifact=f0-baseline")
        print(f"shards={json.dumps([i for i, share in enumerate(shares(keys, SHARDS)) if share])}")
    elif command == "cap":
        lean = subprocess.check_output(["elan", "which", "lean"], cwd=CLI.parents[3] / "Surface", text=True).strip()
        cap(Path(args[0]).resolve(), shutil.which("elan"), Path(lean).resolve(strict=True))
    elif command == "library":
        library(Path(args[0]).resolve())
    elif command == "shard":
        binary, home, out = (Path(x).resolve() for x in args[:3])
        shard(binary, home, out, int(args[3]))
    elif command == "row":
        binary, out, entry, model, place = args
        Path(place).write_text(json.dumps(row(Path(binary), Path(out), (entry, model))))
    elif command == "record":
        record(Path(args[0]).resolve())
    elif command == "summary":
        raise SystemExit(summary(os.environ["RUN"], Path(args[0]), Path(args[1])))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()

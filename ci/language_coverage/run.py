"""Capture ordinary and experimental results without invoking an expectation grader."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import uuid
from time import monotonic
from resource import getrusage, RUSAGE_CHILDREN

from cases import BIN, CASES, DUMPS, FLAGS, HERE
from inventory import require
from expansion import additions, files


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def invoke(command):
    proc = subprocess.run(command, capture_output=True, text=True)
    require(not proc.stderr, (command, proc.stderr[:500]))
    return [proc.returncode, json.loads(proc.stdout)]


def collect(entry, model, log):
    cmd = [BIN, "check", entry, "--model", model]
    lowered = []
    for tool in DUMPS:
        code, graph = invoke([tool, entry])
        require(code == 0 and graph["entry"] == entry, graph.get("error", entry))
        lowered.append(graph["lowered"][model])
        require(sorted(f["path"] for f in graph["files"]) == sorted(files(entry)), entry)
    require(lowered[1] is None, (model, lowered))
    stock = invoke(cmd + ["--json", "--no-cache"])
    log.write_text("")
    answer = invoke(cmd + FLAGS)
    attempts = []
    for line in log.read_text().splitlines():
        a = json.loads(line)
        attempts.append({k: a[k] for k in ("model", "request", "status", "statement", "reason", "route")}
                        | {k: a[k]["processes"] for k in ("audit", "replay")})
    print(model, lowered, stock[0], stock[1]["outcome"], answer[0], answer[1]["result"]["status"], flush=True)
    stock[1] = {k: stock[1][k] for k in ("outcome", "unchecked", "trace", "back_to") if k in stock[1]}
    return dict(command=cmd, files={p: digest(p) for p in files(entry)}, lowered=lowered, stock=stock,
                answer=answer, attempts=attempts)


if __name__ == "__main__":
    start = monotonic()
    cases = CASES | additions()
    selected = sys.argv[2:] or list(cases)
    require(len(set(selected)) == len(selected) and set(selected) <= cases.keys(), "bad selection")
    lean = subprocess.check_output(["elan", "which", "lean"], cwd="formal/Surface", text=True).strip()
    tools = {t: digest(t) for t in [BIN, *DUMPS]}
    tools["lean"] = digest(lean)
    data = dict(revision=sys.argv[1], run=uuid.uuid4().hex, flags=FLAGS, ordinary=["--json", "--no-cache"],
                date=datetime.now(timezone.utc).date().isoformat(), tools=tools,
                harness={name: digest(HERE / name) for name in ("cases.py", "run.py", "expansion.py", "catalog.tsv", "sources.sha256", "justfile")}, cases={})
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        for name in selected:
            pair = cases[name]
            data["cases"][name] = [collect(*case, log) for case in pair]
    data["measurement"] = dict(wall_seconds=round(monotonic() - start, 3),
                               peak_child_kib=getrusage(RUSAGE_CHILDREN).ru_maxrss,
                               runner=os.getenv("GITHUB_RUN_ID", "local"))
    (HERE / "raw.json").write_text(json.dumps(data, separators=(",", ":")) + "\n")

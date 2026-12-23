"""Check expanded contexts separately from canonical V2 graph outcomes."""
import csv
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from unify import HERE, key, read

FIELDS = "entry model phase why excluded pending starts extraction v2".split()


def scan(root):
    with (root / "induction/Expanded.log").open() as f:
        rows = [dict(zip(FIELDS, r[1:], strict=True)) for r in csv.reader(f, delimiter="\t")
                if r and r[0] == "ROW"]
    baseline = read(HERE.parents[2] / "census/models.tsv")
    if len(rows) != 294 or list(map(key, rows)) != list(map(key, baseline)):
        raise ValueError("expanded identity drift")
    return rows


def check(d, lean, lib, row):
    if not re.fullmatch(r"\w+", row["model"]):
        raise ValueError(key(row))
    job = (HERE / "Context.lean.in").read_text().replace("@model@", row["model"])
    (d / "Context.lean").write_text(job)
    (d / "ContextAudit.lean").write_bytes((HERE / "ContextAudit.lean").read_bytes())
    for name, limit in [("Context", 45), ("ContextAudit", 8)]:
        cmd = [lean, "-j1", "-M4096", "-s65536", "-DwarningAsError=true"]
        if name == "Context":
            cmd.extend(["-o", "Context.olean"])
        log = d / (name + ".log")
        with log.open("wb") as f:
            try:
                result = subprocess.run([*cmd, name + ".lean"], cwd=d, timeout=limit,
                                        env=dict(os.environ, LEAN_PATH=f"{d}:{lib}"),
                                        stdout=f, stderr=subprocess.STDOUT)
            except subprocess.TimeoutExpired:
                return "resource", name + " timeout"
        if result.returncode:
            text = log.read_text(errors="replace")
            if name == "Context" and (m := re.search("search refused: unsupported: (.*)", text)):
                return "unsupported", m[1]
            for token in ("limit: ", "out of memory", "excessive memory consumption",
                          "maximum number of heartbeats", "maximum recursion depth", "stack overflow"):
                if token in text:
                    return "resource", name + " " + token + text.split(token, 1)[1].splitlines()[0][:60]
            raise ValueError((key(row), text[:700]))
    states, failure = json.loads((d / "candidate.json").read_text())
    if failure is None:
        return "context safe", str(len(states)) + " states"
    return "context violation", json.dumps(failure, separators=(",", ":"))


def run(root, lean):
    graphs = (root / "induction/graphs").read_bytes().splitlines()
    files = read(HERE.parents[2] / "census/files.tsv")
    by_entry = {r["entry"]: g for r, g in zip(files, graphs, strict=True)}
    out = root / "expanded"
    out.mkdir()
    with (out / "results.tsv").open("x") as log:
        writer = csv.writer(log, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "outcome", "detail", "ms"])
        for index, row in enumerate(scan(root)):
            if row["phase"] != "new":
                continue
            if row["extraction"] != "unsupported" or row["v2"] == "ready":
                raise ValueError(("new proof job required", key(row)))
            d = out / f"case{index:02}"
            d.mkdir()
            (d / "graph.json").write_bytes(by_entry[row["entry"]])
            start = time.monotonic()
            outcome, detail = check(d, lean, root / "finite/lib", row)
            writer.writerow([*key(row), outcome, detail, round(1000 * (time.monotonic() - start))])
            log.flush()
            print(index, *key(row), outcome, detail, flush=True)


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))

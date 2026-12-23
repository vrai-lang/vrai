"""One bounded search, replay and proof inventory per integrated loaded identity."""
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
OUT, LEAN, DUMP = map(Path, sys.argv[1:])
FUEL = 512
LIMITS = {"Witness": 15, "Replay": 45, "Audit": 8}
FIELDS = ("id entry model scope excluded outcome detail states search_ms replay_ms audit_ms proof_ms controls_ms").split()


def table(path):
    with (HERE / path).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def export():
    files = table("../../census/files.tsv")
    data = subprocess.check_output([DUMP, *(r["entry"] for r in files)], cwd=ROOT, timeout=90)
    graphs = {}
    for r, line in zip(files, data.splitlines(), strict=True):
        path = r["entry"]
        if (hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != r["source_sha256"]
                or hashlib.sha256(line).hexdigest() != r["graph_sha256"]
                or json.loads(line)["entry"] != path):
            raise ValueError(path)
        graphs[path] = line
    return graphs


def check(d, module, name, template="", replacements=None):
    source = (HERE / (template + module + ".lean.in")).read_text()
    for key, value in (replacements or {}).items():
        source = source.replace(f"@{key}@", value)
    (d / (module + ".lean")).write_text(source.replace("@model@", name).replace("@fuel@", str(FUEL)))
    stage = {"Start": "Replay", "StartAudit": "Audit", "TableBridge": "Replay", "TableAudit": "Audit"}
    limit = LIMITS[stage.get(module, module)]
    memory = 8192 if module == "Replay" else 4096
    args = [LEAN, "-j1", f"-M{memory}", "-s65536", "-DwarningAsError=true"]
    if not module.endswith("Audit"):
        args.extend(["-o", module + ".olean"])
    args.append(module + ".lean")
    log = d / (module + ".log")
    with log.open("wb") as f:
        try:
            result = subprocess.run(args, cwd=d, env=dict(os.environ, LEAN_PATH=f"{d}:{OUT}/lib"),
                                    stdout=f, stderr=subprocess.STDOUT, timeout=limit)
        except subprocess.TimeoutExpired:
            return "resource", module + " timeout"
    if result.returncode == 0:
        return None
    text = log.read_text(errors="replace")
    if template == "Bound" and module == "Witness" and "search refused: canonical match refusal" in text:
        return "refused", "canonical match admission"
    if module == "Witness" and (refusal := re.search(r"search refused: unsupported: (.*)", text)):
        return "unsupported", refusal[1]
    for token in ("limit: ", "out of memory", "excessive memory consumption", "maximum number of heartbeats",
                  "maximum recursion depth", "stack overflow"):
        if token in text:
            return "resource", module + " " + token + text.split(token, 1)[1].splitlines()[0][:60]
    return "failed", module + " exit " + str(result.returncode)


def attempt(index, row, graph, template=""):
    d = OUT / f"case{index:02}"
    d.mkdir()
    (d / "graph.json").write_bytes(graph)
    model = row["model"]
    if not re.fullmatch(r"\w+", model) or model not in json.loads(graph)["models"]:
        raise ValueError(model)
    record = dict(id=index, entry=row["entry"], model=model, excluded=row["excluded"])
    record["scope"] = "full" if row["excluded"] == "-" else "projected"
    for module, field in zip(LIMITS, ("search_ms", "replay_ms", "audit_ms"), strict=True):
        start = time.monotonic()
        error = check(d, module, model, template)
        record[field] = round(1000 * (time.monotonic() - start))
        if error:
            record["outcome"], record["detail"] = error
            return record
        if module == "Witness":
            witness = json.loads((d / "candidate.json").read_text())
            omitted = ",".join(f"{k}@{i}" for k, i in witness["omitted"]) or "-"
            positions = ",".join(x.split(":", 1)[0] for x in row["excluded"].split(","))
            if omitted != (positions if template == "Expanded" else row["excluded"]):
                raise ValueError((d, omitted, row))
            record["states"] = len(witness["states"])
    times = re.findall(r"^time: (\d+)ms$", (d / "Replay.log").read_text(), re.M)
    record["proof_ms"], record["controls_ms"] = times
    failure = witness["failure"]
    record["outcome"] = "safe" if failure is None else "violation"
    record["detail"] = "-" if failure is None else json.dumps(failure, separators=(",", ":"))
    return record


def main():
    rows = table("../census/integrated/integrated.tsv")
    jobs = [r for r in rows if r["stage"] in ("loaded", "admitted")]
    if len(rows) != 294 or len(jobs) != 50 or len({(r["entry"], r["model"]) for r in jobs}) != 50:
        raise ValueError("integrated census drift")
    priority = ["lost_update", "die_hard", "lock", "history_idioms", "stock_ledger"]
    jobs.sort(key=lambda r: priority.index(Path(r["entry"]).stem)
              if Path(r["entry"]).stem in priority else len(priority))
    graphs = export()
    previous = {(r["entry"], r["model"]): r for r in table("match.tsv")}
    counts = Counter()
    regressions = []
    with (OUT / "results.tsv").open("x") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, restval="-", delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for index, row in enumerate(jobs):
            record = attempt(index, row, graphs[row["entry"]])
            old = previous[row["entry"], row["model"]]
            if old["outcome"] in {"safe", "violation"} and any(
                    str(record.get(k)) != old[k] for k in ("outcome", "states", "excluded", "detail")):
                regressions.append((row["entry"], row["model"]))
            writer.writerow(record)
            f.flush()
            counts[record["outcome"]] += 1
            print(index, row["model"], record["outcome"], record["detail"], flush=True)
    print(counts)
    if regressions:
        raise ValueError(("lost earlier verdicts", regressions))
    if counts["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

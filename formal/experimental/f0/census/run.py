"""Inventory parser identities and attempt each admitted safety theorem in isolation."""
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT, LANE, LEAN, DUMP = map(Path, sys.argv[1:])
WORK = OUT / "census"


def check(source):
    result = subprocess.run(
        [sys.executable, "-B", LANE, "--lean-path", OUT / "lib", LEAN,
         "-j1", "-M4096", "-s65536", "-DwarningAsError=true", source],
        cwd=WORK, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (WORK / source).with_suffix(".log").write_text(result.stdout)
    return result


def attempt(index, graph, model):
    if not re.fullmatch(r"\w+", model):
        raise ValueError(model)
    stem = f"Model{index}"
    (WORK / f"{stem}.json").write_text(graph + "\n")
    template = (HERE / "Attempt.lean.in").read_text()
    source = template.replace("@graph@", f"{stem}.json").replace("@model@", model)
    (WORK / f"{stem}.lean").write_text(source)
    result = check(f"{stem}.lean")
    log = result.stdout
    if result.returncode:
        if any(s in log for s in ("maximum number of heartbeats", "out of memory",
                                  "maximum recursion depth", "stack overflow")):
            return "resource-limited", stem, "-", "-"
        if "omega could not prove" in log or "unsolved goals" in log:
            return "unresolved", stem, "-", "-"
        raise RuntimeError(log[:1500])
    times = re.findall(r"^time: (\d+)ms$", log, re.M)
    audits = re.findall(r"^AUDIT (\[.*\])$", log, re.M)
    if len(times) != 1 or len(audits) != 1:
        raise RuntimeError(log[:1500])
    return "proved safe", stem, times[0], audits[0]


def blockers(items, model, reason):
    # Retain all offending tags in source order for the two coarse frame gaps.
    if reason == "frame: declaration":
        tags = [next(iter(i)) for i in items]
        return [t for t in tags if t not in {"Const", "Type", "Struct", "Impl", "Fn", "Model"}]
    if reason == "frame: model entry":
        tags = [e["Set"]["key"]["text"] if "Set" in e else next(iter(e))
                for e in model["entries"]]
        return [t for t in tags if t not in {"Atoms", "Const", "init", "next",
                                             "assumptions", "invariants", "deadlock"}]
    return []


def main():
    WORK.mkdir()
    paths = sorted(str(p.relative_to(ROOT)) for part in ("examples", "specs")
                   for p in (ROOT / "spock" / part).rglob("*.spock"))
    graphs = subprocess.check_output([DUMP, *paths], cwd=ROOT, text=True)
    (WORK / "graphs").write_text(graphs)
    jobs = {}
    with (WORK / "files.tsv").open("w") as f:
        print("entry", "models", "source_sha256", "graph_sha256", sep="\t", file=f)
        for path, line in zip(paths, graphs.splitlines(), strict=True):
            graph = json.loads(line)
            items = graph["files"][0]["ast"]["items"]
            models = [i["Model"] for i in items if "Model" in i]
            names = [m["name"]["text"] for m in models]
            if (graph["entry"] != path or graph["files"][0]["path"] != path
                    or names != graph["models"] or len(set(names)) != len(names)):
                raise ValueError(path)
            print(path, len(names), hashlib.sha256((ROOT / path).read_bytes()).hexdigest(),
                  hashlib.sha256(line.encode()).hexdigest(), sep="\t", file=f)
            for name, model in zip(names, models):
                jobs[path, name] = line, items, model
    (WORK / "Census.lean").write_bytes((HERE / "Census.lean").read_bytes())
    scan = check("Census.lean")
    scan.check_returncode()
    counts = Counter()
    with (WORK / "models.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "result", "reader", "detail", "job", "ms", "axioms"])
        for row in scan.stdout.splitlines():
            if not row.startswith("ROW\t"):
                continue
            _, path, name, reason, detail = row.split("\t")
            graph, items, model = jobs.pop((path, name))
            tags = blockers(items, model, reason)
            if reason == "unknown" or (reason in {"frame: declaration", "frame: model entry"}
                                       and not tags):
                raise ValueError(row)
            status, job, ms, axioms = "unsupported", "-", "-", "-"
            if reason == "admitted":
                status, job, ms, axioms = attempt(sum(counts.values()), graph, name)
            elif reason == "fuel":
                status = "resource-limited"
            counts[status] += 1
            writer.writerow([path, name, status, reason, ",".join(tags) or detail or "-",
                             job, ms, axioms])
    if jobs:
        raise ValueError(list(jobs))
    print(len(paths), "files,", sum(counts.values()), "models")
    for label in ("proved safe", "unsupported", "unresolved", "resource-limited",
                  "independently replayed violation"):
        print(label, counts[label])


if __name__ == "__main__":
    main()

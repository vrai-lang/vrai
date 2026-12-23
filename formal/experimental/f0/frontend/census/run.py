"""Independent exports, comparison to the frozen identities and real proof jobs."""
import csv
import hashlib
import json
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
ROOT = F0.parents[2]
OUT, LANE, LEAN, DUMP = map(Path, sys.argv[1:5])
if sys.argv[5:] == ["--integrated"]:
    HERE = HERE / "integrated"
elif sys.argv[5:]:
    raise ValueError(sys.argv[5:])
BASE = F0 / "census"


def check(module, compile=True):
    cmd = [sys.executable, "-B", LANE, "--lean-path", OUT / "lib", LEAN,
           "-j1", "-M4096", "-s65536", "-DwarningAsError=true"]
    if compile:
        cmd.extend(["-o", f"lib/{module}.olean"])
    result = subprocess.run([*cmd, f"{module}.lean"], cwd=OUT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    (OUT / f"{module}.log").write_text(result.stdout)
    if result.returncode:
        if module.startswith("Model"):
            if any(x in result.stdout for x in ("maximum number of heartbeats",
                    "out of memory", "maximum recursion depth", "stack overflow")):
                return "resource-limited"
            if "omega could not prove" in result.stdout or "unsolved goals" in result.stdout:
                return "unresolved"
        raise RuntimeError(result.stdout[:1500])
    return result.stdout


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    files = read(BASE / "files.tsv")
    baseline = read(BASE / "models.tsv")
    paths = sorted(str(p.relative_to(ROOT)) for part in ("examples", "specs")
                   for p in (ROOT / "spock" / part).rglob("*.spock"))
    if paths != [f["entry"] for f in files] or len(paths) != 166 or len(baseline) != 294:
        raise ValueError("corpus drift")
    graphs = subprocess.check_output([DUMP, *paths], cwd=ROOT)
    (OUT / "graphs").write_bytes(graphs)
    source = {}
    for f, line in zip(files, graphs.splitlines(), strict=True):
        entry = f["entry"]
        if (sha((ROOT / entry).read_bytes()) != f["source_sha256"]
                or sha(line) != f["graph_sha256"] or json.loads(line)["entry"] != entry):
            raise ValueError(entry)
        source[entry] = line
    shutil.copy(HERE / "Scan.lean", OUT)
    rows = [s.split("\t")[1:] for s in check("Scan", False).splitlines() if s.startswith("ROW\t")]
    counts = Counter()
    jobs = []
    with (OUT / "models.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry","model","baseline","stage","reason","excluded","result","job","ms"])
        for i, (old, row) in enumerate(zip(baseline, rows, strict=True)):
            entry, m, stage, reason, excluded = row
            if (entry, m) != (old["entry"], old["model"]) or not re.fullmatch(r"\w+", m):
                raise ValueError(row)
            result = "resource-limited" if reason == "fuel" else "unsupported"
            job = ms = "-"
            if stage == "admitted":
                job = f"Model{i}"
                (OUT / f"{job}.json").write_bytes(source[entry] + b"\n")
                template = "Dispatch.lean.in" if reason == "dispatch" else "Attempt.lean.in"
                tmpl = (HERE / template).read_text()
                (OUT / f"{job}.lean").write_text(tmpl.replace("@model@", m).replace("@job@", job))
                log = check(job)
                if log in ("unresolved","resource-limited"):
                    result = log
                else:
                    ms, = re.findall(r"^time: (\d+)ms$", log, re.M)
                    result = "proved"
                    jobs.append(job)
                print(entry, m, result, ms, flush=True)
            counts[stage] += 1
            counts[result] += 1
            writer.writerow([entry,m,old["reader"],stage,reason,excluded,result,job,ms])
    audit = (HERE / "Audit.lean.in").read_text()
    (OUT / "Audit.lean").write_text(audit.replace("@imports@", "".join(
        f"import {j}\n" for j in jobs)).replace("@roots@", "".join(
        f", ``{j}.censusSafe" for j in jobs)))
    print(check("Audit", False))
    print(counts)


if __name__ == "__main__":
    main()

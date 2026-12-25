"""Compare the unchanged F0 census to a fresh, single-file composition pass."""
import csv
import hashlib
import subprocess
import sys
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parents[5]
out = Path(sys.argv[2])


def rows(name):
    with Path("census", name + ".tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def export():
    files = rows("files")
    graphs = subprocess.check_output([sys.argv[3], *(r["entry"] for r in files)], cwd=root)
    for r, line in zip(files, graphs.splitlines(), strict=True):
        if sha((root / r["entry"]).read_bytes()) != r["source_sha256"] or sha(line) != r["graph_sha256"]:
            raise ValueError(r["entry"])
        if r["entry"] in {"spock/examples/stock_ledger.spock", "spock/examples/museum_capacity.spock",
                          "spock/specs/history_idioms.spock"}:
            (out / "src" / Path(r["entry"]).with_suffix(".json").name).write_bytes(line)
    (out / "src/graphs").write_bytes(graphs)
    print(len(files), "source and graph hashes matched")


def report():
    log = (out / "ModelCensus.log").read_text().splitlines()
    header = ["entry", "model", "original", "flattened", "projected", "invariants", "pending"]
    cases = {"inheritance": [], "initializer": [], "all": []}
    with (out / "models.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        for baseline, line in zip(rows("models"), log, strict=True):
            tag, path, name, old, flat, frame, requests, pending = line.split("\t")
            if (tag, path, name) != ("ROW", baseline["entry"], baseline["model"]):
                raise ValueError(line)
            if (frame == "ready") != requests.isdecimal():
                raise ValueError(line)
            if old == "ready" and (flat != old or frame != old):
                raise ValueError(line)
            writer.writerow([path, name, old, flat, frame, requests, pending])
            cases["all"].append((old, flat, frame))
            cohort = {"frame: model base": "inheritance",
                      "construct: constant value on the declaration": "initializer"}.get(baseline["reader"])
            if cohort:
                if old != baseline["reader"].replace(": ", " ") or flat.startswith("F0.") or flat == old:
                    raise ValueError(line)
                cases[cohort].append((old, flat, frame))
    for group, expected in zip(cases, [51, 11, 294], strict=True):
        data = cases[group]
        if len(data) != expected:
            raise ValueError(group)
        print(group, len(data), "ready (original, flattened, projected)",
              [col.count("ready") for col in zip(*data)])
        print(Counter(frame for _, _, frame in data))


if sys.argv[1] == "export":
    export()
elif sys.argv[1] == "report":
    report()
else:
    raise ValueError(sys.argv[1])

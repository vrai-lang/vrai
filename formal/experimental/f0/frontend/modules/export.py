"""Pin both parser input and graph bytes to the existing F0 census."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

dump, out = map(Path, sys.argv[1:])
census = Path(__file__).resolve().parents[2] / "census"
with (census / "files.tsv").open() as f:
    files = list(csv.DictReader(f, delimiter="\t"))
with (census / "models.tsv").open() as f:
    targets = {(r["entry"], r["model"]) for r in csv.DictReader(f, delimiter="\t")
               if r["reader"] in {"frame: one entry unit, no imports", "frame: declaration"}}
graphs = subprocess.check_output([dump, *(f["entry"] for f in files)]).splitlines()
(out / "src/corpus").write_bytes(b"\n".join(graphs) + b"\n")
with (out / "src/graphs").open("wb") as dest:
    for row, line in zip(files, graphs, strict=True):
        path = row["entry"]
        if Path(path).parent == Path("spock/specs"):
            (out / "src" / Path(path).with_suffix(".json").name).write_bytes(line)
        if (sha256(Path(path).read_bytes()).hexdigest() != row["source_sha256"]
                or sha256(line).hexdigest() != row["graph_sha256"]):
            raise ValueError(path)
        if any((path, model) in targets for model in json.loads(line)["models"]):
            dest.write(line + b"\n")
print(len(files), "source and graph pairs matched,", len(targets), "target models")

"""Generate closed kernel statements from pinned input graphs and Wave 3 scope."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
HEADER = """import CanonicalCompatibility
import CanonicalQuote
open F0.Canonical
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
"""
REFUSED = {("spock/specs/barriers.spock", "six"): "match admission",
           ("spock/specs/lock_hs.spock", "two_procs"): "match admission",
           ("spock/specs/two_phase_btm.spock", "three_rms"): "ambiguous name"}


def rows(path: Path) -> list[dict[str, str]]:
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def coverage(text: str) -> str:
    if text == "-":
        return ".full"
    omitted, pending = [], []
    for item in text.split(","):
        key, value = item.split("@")
        if key == "refines":
            i, target, method = value.split(":", 2)
            pending.append(f"({int(i)}, {json.dumps(target.split('::'))}, {json.dumps(method.split('::'))})")
        else:
            omitted.append(f"({json.dumps(key)}, {int(value)})")
    return f"(.projected [{', '.join(omitted)}] [{', '.join(pending)}])"


def main(out: Path) -> None:
    graphs = {}
    files = rows(HERE.parents[1] / "census/files.tsv")
    for info, line in zip(files, (out / "graphs").read_bytes().splitlines(), strict=True):
        path = info["entry"]
        if sha256(line).hexdigest() != info["graph_sha256"] or json.loads(line)["entry"] != path:
            raise ValueError(path)
        graphs[path] = line
    data = rows(HERE.parent / "census/unified/unified.tsv")
    jobs = [r for r in data if int(r["starts"])]
    if len(files) != 166 or len(data) != 294 or len(jobs) != 84 or sum(
            r["graph_load"] == "ready" for r in jobs) != 50:
        raise ValueError("cohort drift")
    jobs.sort(key=lambda r: r["graph_load"] != "ready")
    (out / "generic_pipeline.json").write_bytes(graphs["spock/examples/generic_pipeline.spock"])
    manifest = []
    batches: list[list[str]] = []
    last = ""
    size = 0
    for i, row in enumerate(jobs):
        entry, name = row["entry"], row["model"]
        if entry != last:
            if not batches or size + len(graphs[entry]) > 160000 or len(batches[-1]) > 15:
                batches.append([HEADER])
                size = 0
            size += len(graphs[entry])
            last = entry
            graph = f"graph{i}"
            (out / f"{graph}.json").write_bytes(graphs[entry])
            batches[-1].append(f'def {graph} : Surface.Graph := inputGraph% "{graph}.json"')
        args = f"{graph} {json.dumps(name)}"
        scope = coverage(row["exclusions"])
        count = int(row["starts"])
        if (entry, name) in REFUSED:
            outcome = "refused"
            claim = (f"matchGap {args} = true" if REFUSED[entry, name] == "match admission"
                     else f"refusal {args} = some {json.dumps(REFUSED[entry, name])}")
            batches[-1].append(f'#time theorem refused{i} : {claim} := by decide +kernel')
        else:
            outcome = "initialized"
            batches[-1].append(f'#time theorem initialized{i} : Initialized {args} {scope} {count} := initialized (by decide +kernel)')
            if row["graph_load"] == "ready":
                outcome = "compatible"
                batches[-1].append(f'#time theorem compatible{i} : Compatible {args} {scope} := compatible initialized{i} (by rfl)')
        manifest.append((f"Batch{len(batches)}", i, entry, name, outcome, row["exclusions"], count))
    for i, lines in enumerate(batches, 1):
        batch = f"Batch{i}"
        lines.insert(1, f"namespace {batch}")
        lines.append(f"end {batch}")
        (out / f"{batch}.lean").write_text("\n".join(lines) + "\n")
    with (out / "jobs.tsv").open("w") as f:
        csv.writer(f, delimiter="\t", lineterminator="\n").writerows(manifest)
    print(" ".join(f"Batch{i}" for i in range(1, len(batches)+1)))


if __name__ == "__main__":
    main(Path(sys.argv[1]))

"""Compare what two builds of the reader make of every model of the corpus and of the controls.

    python3 -B readers.py OLD NEW OUT LEAN DUMP

OLD and NEW are builds with the modules that Readers.lean imports, OLD of a commit before the limits of V11Core and V11Elab
went. OUT must not exist yet. A model that both read must be read as the same term, by every reader. A refusal may become
a context, or another refusal further on, if it was one for size. Where a term has changed, BINDERS has the model: a
binder over `Map<K, V>` once left out the maps without some of the keys. Observed, not proved.
"""
import csv
import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import ROOT, table  # noqa: E402
sys.path.append(str(LANE.parent))
from worker_limit import limited  # noqa: E402

OLD, NEW, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:6])
SIZE = ("fuel", "budget", "depth", "too deep")
BINDERS = {("limits", "some_keys"), ("limits", "some_keys_bad"), ("limits", "partial"), ("limits", "partial_bad")}


def read(build: Path, graph: Path) -> dict[tuple[str, str], tuple[str, str]]:
    r = subprocess.run([LEAN, "-j1", "-s262144", "--run", HERE / "Readers.lean", graph], capture_output=True, text=True,
                       timeout=1800, env=dict(os.environ, LEAN_PATH=str(build / "lib")))
    said = r.stdout + r.stderr
    if "uncaught exception: " in said:
        # Two controls of floats have a pattern that no graph can hold.
        return {("-", "graph"): ("refused", said.split("uncaught exception: ")[1].splitlines()[0].replace(str(graph), "graph"))}
    if r.returncode:
        raise SystemExit(f"{build.name} {graph.name}: {r.stdout[-300:]}{r.stderr[-600:]}")
    rows = [x.split("\t") for x in r.stdout.splitlines() if x.startswith(str(graph))]
    return {(model, reader): (kind, "\t".join(rest)) for _, model, reader, kind, *rest in rows}


def main() -> None:
    OUT.mkdir()
    controls = sorted((LANE / "controls").rglob("*.spock"))
    sources = [(ROOT, str(p.relative_to(ROOT))) for p in controls if "\nmodel " in p.read_text()]
    sources += [(ROOT, r["entry"]) for r in table(LANE.parent.parent / "census/files.tsv") if r["models"] != "0"]

    def compare(source: tuple[Path, str]) -> list[tuple[str, str, str, str, str]]:
        root, entry = source
        graph = OUT / (entry.replace("/", "_") + ".json")
        graph.write_bytes(subprocess.run([DUMP, entry], cwd=root, capture_output=True, check=True, timeout=60).stdout)
        old, new = read(OLD, graph), read(NEW, graph)
        if {m for m, _ in old} != {m for m, _ in new}:
            raise SystemExit(f"{entry}: other models")
        rows = []
        # Of a model with many starts, only `readC` is written.
        for model, reader in sorted(old.keys() & new.keys()):
            (kind, text), (now, after) = old[model, reader], new[model, reader]
            if (kind, text) == (now, after):
                verdict = "same" if kind == "read" else "refused alike"
            elif kind == "refused" and any(s in text for s in SIZE):
                verdict = "was refused for size"
            else:
                verdict = "binder" if (Path(entry).stem, model) in BINDERS else "DIFFERS"
            rows.append((entry, model, reader, verdict, "" if verdict in ("same", "refused alike") else
                         f"{kind} {text} -> {now} {after}".replace("\t", " ")))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        rows = [row for found in pool.map(compare, sources) for row in found]
    with (OUT / "readers.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "reader", "result", "detail"])
        writer.writerows(rows)
    for row in rows:
        if row[3] not in ("same", "refused alike"):
            print(*row, sep="\t")
    counts = Counter(r[3] for r in rows)
    print(len({r[:2] for r in rows}), "models:", dict(counts))
    raise SystemExit("DIFFERS" in counts)


if __name__ == "__main__":
    main()

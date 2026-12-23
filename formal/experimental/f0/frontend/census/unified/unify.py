"""Run the finite engine on the fresh integrated selection and join by identity."""
import csv
import runpy
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
FINITE = HERE.parent.parent / "finite"
TIMES = ("search_ms", "replay_ms", "audit_ms", "proof_ms", "controls_ms")


def key(row):
    return row["entry"], row["model"]


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def combine(row, finite):
    loaded = row["stage"] in ("admitted", "loaded")
    if loaded != (finite is not None):
        raise ValueError(("finite coverage", key(row)))
    exclusions = row["excluded"]
    scope = "full" if exclusions == "-" else "projected"
    induction = row["induction"]
    if induction == "proved":
        induction = {"canonical": "canonical", "dispatch": "elaboration-only"}[row["proof_input"]]
    elif induction == "-":
        induction = "unsupported" if loaded else "not loaded"
    elif induction not in ("resource-limited", "unresolved"):
        raise ValueError(("induction", row))
    trace = row["result"] == "replayed violation"
    f = finite or {}
    outcome = f.get("outcome", "not loaded")
    if loaded:
        if key(f) != key(row) or f["excluded"] != exclusions or f["scope"] != scope:
            raise ValueError(("selection mismatch", key(row), f))
        if outcome not in ("safe", "violation", "resource", "unsupported"):
            raise ValueError(("finite failure", f))

    # Even a conflict involving an elaborated proof blocks publication.
    proved = induction in ("canonical", "elaboration-only")
    if (proved or outcome == "safe") and (trace or outcome == "violation"):
        raise ValueError(("safety conflict", key(row), induction, trace, outcome))
    overlap = "-"
    if proved and outcome == "safe":
        overlap = induction + "+closure"
    elif trace and outcome == "violation":
        overlap = "two replays"
    canonical = "-"
    if trace or outcome == "violation":
        canonical = "violation"
    elif induction == "canonical" or outcome == "safe":
        canonical = "safe"

    settings = {s.partition("@")[0] for s in exclusions.split(",")}
    return dict(entry=row["entry"], model=row["model"], stage=row["stage"],
                reason=row["reason"], exclusions=exclusions,
                safety_scope=scope if loaded else "-",
                temporal_request=("excluded" if "properties" in settings else "none")
                if loaded else "unassessed",
                induction_outcome=induction, independent_replay="violation" if trace else "-",
                finite_attempt=outcome,
                finite_closure_outcome=scope + " safe" if outcome == "safe" else "-",
                finite_refutation_outcome=scope + " violation" if outcome == "violation" else "-",
                overlap=overlap, distinct_canonical_outcome=canonical,
                induction_ms=row["ms"], independent_replay_ms=row["replay_ms"],
                finite_case=f.get("id", "-"), finite_detail=f.get("detail", "-"),
                finite_states=f.get("states", "-"),
                **{"finite_" + field: f.get(field, "-") for field in TIMES})


def run():
    # The finite CLI takes the same three arguments. Reuse its checked job
    # and hash-pinned exporter, bypassing only its frozen 50-row scheduler.
    out = Path(sys.argv[1])
    engine = runpy.run_path(str(FINITE / "run.py"))
    induction = out.parent / "induction"
    rows = read(induction / "integrated.tsv")
    identities = list(map(key, rows))
    if (len(set(identities)) != 294 or
            identities != list(map(key, read(HERE.parents[2] / "census/models.tsv")))):
        raise ValueError("identity drift")
    graphs = engine["export"]()
    if list(graphs.values()) != (induction / "graphs").read_bytes().splitlines():
        raise ValueError("different exported graphs")

    joined = []
    with (out / "results.tsv").open("x") as log:
        writer = csv.DictWriter(log, engine["FIELDS"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for index, row in enumerate(rows):
            job = None
            if row["stage"] in ("loaded", "admitted"):
                job = engine["attempt"](index, row, graphs[row["entry"]])
                writer.writerow(job)
                log.flush()
                print(index, *key(row), job["outcome"], flush=True)
            joined.append(combine(row, job))

    # No unified table until every pair has passed consistency checks.
    with (out.parent / "unified.tsv").open("x") as dest:
        writer = csv.DictWriter(dest, list(joined[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(joined)
    for field in ("stage", "induction_outcome", "finite_attempt", "finite_closure_outcome",
                  "finite_refutation_outcome", "overlap", "distinct_canonical_outcome"):
        print(field, Counter(r[field] for r in joined))


if __name__ == "__main__":
    run()

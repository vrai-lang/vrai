"""Publish a single result only after both cohorts and every exclusion agree."""
import csv
import sys
from collections import Counter
from pathlib import Path

from expanded import scan
from unify import combine, key, read


def index(path, expected):
    jobs = read(path)
    if list(map(key, jobs)) != expected:
        raise ValueError(("job order or coverage", path))
    return {key(j): j for j in jobs}


def merge(old, source, job):
    phase = source["phase"]
    prior = old["stage"] in {"admitted", "loaded"}
    if key(old) != key(source) or prior != (phase == "prior"):
        raise ValueError(("load drift", key(old)))
    pending = source["pending"]
    row = old.copy()
    if prior:
        if (source["v2"] != "ready" or pending != "-" or old["excluded"] != source["excluded"] or
                (old["stage"] == "admitted") != (source["extraction"] != "unsupported")):
            raise ValueError(("projection or extraction drift", key(old)))
    else:
        row.update(stage="loaded" if phase == "new" else phase, reason=source["why"],
                   excluded=source["excluded"])
    if pending != "-":
        row["excluded"] = ",".join(x for x in (row["excluded"], pending) if x != "-")
    context = elapsed = "-"
    if phase == "new":
        if source["v2"] == "ready" or source["extraction"] != "unsupported":
            raise ValueError(("missing V2 proof attempt", key(row)))
        outcome = job["outcome"]
        if outcome not in {"unsupported", "resource", "context safe", "context violation"}:
            raise ValueError(("unbound context verdict", key(row)))
        if outcome in {"context safe", "context violation"}:
            context = outcome
            outcome = "unsupported"
        elapsed = job["ms"]
        job = dict(job, outcome=outcome, excluded=row["excluded"],
                   scope="full" if row["excluded"] == "-" else "projected")
        row["reason"] = "expanded extraction refused"
    result = combine(row, job)
    result.update(starts=source["starts"], pending_refinements=pending,
                  graph_load=source["v2"], context_only=context, context_ms=elapsed)
    return result


def publish(root):
    sources = scan(root)
    phases = Counter(s["phase"] for s in sources)
    if phases["prior"] != 50 or phases["new"] != 34:
        raise ValueError(phases)
    jobs = {}
    for folder, phase in [("finite", "prior"), ("expanded", "new")]:
        jobs.update(index(root / folder / "results.tsv",
                          [key(s) for s in sources if s["phase"] == phase]))
    rows = read(root / "induction/integrated.tsv")
    joined = [merge(r, s, jobs.get(key(s))) for r, s in zip(rows, sources, strict=True)]
    if len(set(map(key, joined))) != 294 or len(jobs) != 84:
        raise ValueError("identity drift")
    if sum(r["induction_input"] == "v2-dispatch" for r in joined) != 16:
        raise ValueError("dispatch promotion drift")
    if sum(r["pending_refinements"].count("refines@") for r in joined) != 25:
        raise ValueError("pending refinement drift")
    for i, row in enumerate(joined):
        if row["context_ms"] != "-":
            row["finite_case"] = i
        if row["context_only"] == "context safe" and row["distinct_canonical_outcome"] == "violation":
            raise ValueError(("safety conflict", key(row)))
        if row["context_only"] == "context violation" and row["distinct_canonical_outcome"] == "safe":
            raise ValueError(("safety conflict", key(row)))
    with (root / "unified.tsv").open("x") as dest:
        writer = csv.DictWriter(dest, list(joined[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(joined)
    for field in ("stage", "induction_outcome", "finite_attempt", "finite_closure_outcome",
                  "finite_refutation_outcome", "overlap", "distinct_canonical_outcome", "context_only"):
        print(field, Counter(r[field] for r in joined))


if __name__ == "__main__":
    publish(Path(sys.argv[1]))

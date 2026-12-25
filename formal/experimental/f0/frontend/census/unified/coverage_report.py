"""Keep the Wave 5 review cohort fixed and publish separately audited gains."""
from collections import Counter
from pathlib import Path
import sys

from reconcile import audit, publish
from unify import HERE, key, read


def limits(finite: Path) -> None:
    base = read(HERE / "unified.tsv")
    evidence = read(finite / "limits.tsv")
    expected = {i for i, r in enumerate(base)
                if r["distinct_canonical_outcome"] != "-" and r["safety_scope"] == "projected"}
    projected = set()
    counts = Counter()
    ids = [int(r["id"]) for r in evidence]
    if ids != sorted(set(ids)) or any(i < 0 or i >= len(base) for i in ids):
        raise ValueError("invalid limit identities")
    for j, r in enumerate(evidence):
        i = ids[j]
        row = base[i]
        if key(r) != key(row) or r["exclusions"] != row["exclusions"]:
            raise ValueError(("crossed boundary", i))
        if r["proof"] == "projected":
            projected.add(i)
        elif r["proof"] != "blocked" or row["distinct_canonical_outcome"] != "-":
            raise ValueError(("invalid limit", i))
        counts[r["proof"], r["classification"]] += 1
        audit(finite / f"limits{j - j % 5}" / "Audit.log", [f"limit{i}"])
    if projected != expected or counts != {("projected", "out-of-profile"): 30,
                                         ("projected", "pinned exclusion"): 5,
                                         ("blocked", "-"): 78}:
        raise ValueError(("incomplete frozen profile", counts))
    print("frozen profile", counts)
    print("unloaded expressions", Counter(r["expression"] for r in evidence if r["expression"] != "-"))


if __name__ == "__main__":
    induction, finite, dest = map(Path, sys.argv[1:])
    limits(finite)
    publish(HERE / "unified.tsv", induction, finite, dest, expand=True)

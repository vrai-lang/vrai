"""Compare ordered identities and attribute gains to the first prior blocker."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


def table(path: Path) -> list[dict[str, str]]:
    with path.open() as file:
        return list(csv.DictReader(file, delimiter="\t"))


def report(out: Path) -> None:
    here = Path(__file__).resolve().parent
    old = table(here.parent / "census/integrated/integrated.tsv")
    base = table(out / "integrated.tsv")
    with (out / "LoadingScan.log").open() as log:
        scan = [r[1:] for r in csv.reader(log, delimiter="\t") if r and r[0] == "ROW"]
    gains: Counter[str] = Counter()
    residual: Counter[str] = Counter()
    rows = []
    for prior, before, result in zip(old, base, scan, strict=True):
        path, model, reason, pending, starts, replay = result
        if any((r["entry"], r["model"]) != (path, model) for r in (prior, before)):
            raise ValueError(f"identity drift {path}::{model}")
        loaded = before["stage"] in {"admitted", "loaded"}
        expected = "ready" if loaded else (
            "refused" if before["stage"] == "refused" else before["reason"])
        if replay != expected or (loaded and reason != "ready"):
            raise ValueError(f"baseline drift {path}::{model}: {replay}, {reason}")
        if (reason == "ready") != (int(starts) > 0):
            raise ValueError(f"invalid starts {path}::{model}")
        if reason != "ready":
            residual[reason] += 1
        elif not loaded:
            gains[before["reason"]] += 1
        target = (prior["reason"].startswith("modules: unresolved name ")
                  and before["reason"] == "unresolved model entry")
        if target and not int(pending):
            raise ValueError(f"missing refinement {path}::{model}")
        rows.append((path, model, before["reason"], reason, int(pending), int(starts), target))

    targets = [r for r in rows if r[-1]]
    resolved = [r for r in rows if r[4]]
    if (len(rows), len(targets), len(resolved), sum(r[4] for r in resolved)) != (294, 12, 22, 25):
        raise ValueError("cohort or obligation drift")
    if sum(r[4] for r in targets) != 13 or sum(r[3] == "ready" for r in targets) != 6:
        raise ValueError("CP3 drift")
    if gains != {"unresolved model entry": 9, "construct: range bounds": 11,
                 "construct: record type": 14} or residual.total() != 210:
        raise ValueError(f"unexpected coverage {gains}, {residual}")
    with (out / "loading.tsv").open("w") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "baseline", "result", "pending", "starts", "cp3"])
        writer.writerows(rows)
    print("CP3", Counter(r[3] for r in targets), "requests", sum(r[4] for r in targets))
    print("CP4", len(rows) - residual.total(), "of", len(rows), "gains", gains)
    print("Residual", residual.most_common())
    root = here.parents[4]
    for name in ("b0_safe", "b0_bad"):
        path = f"formal/experimental/b0dep/b0-v1-source/{name}.inventory"
        data = (root / path).read_bytes()
        base_bytes = subprocess.check_output(
            ["git", "show", f"e8d89a4f4f9cd1aac585657196e4b42152514d62:{path}"], cwd=root)
        if data != base_bytes:
            raise ValueError(f"inventory drift {path}")
        print(name, len(data.splitlines()), sha256(data).hexdigest())


if __name__ == "__main__":
    report(Path(sys.argv[1]))

"""Replay the Wave 3 cohort using only P1's canonical reader."""
import csv
import json
import re
import runpy
import time
from collections import Counter

import run
import pieces

coverage = runpy.run_path(str(run.HERE.parent / "canonical/jobs.py"))["coverage"]
FIELDS = [*run.FIELDS[:5], "pending", "claim", *run.FIELDS[5:]]


def statement(witness):
    if witness["policy"] != "canonical-finite/1":
        raise ValueError("unknown finite policy")
    if witness["failure"] is None:
        return "Safe", "Safe subject model scope", "canonical"
    return ("Violation", "Violation subject model scope witness.states (witness.failure.getD .deadlock)",
            "canonical")


def attempt(index, row, graph, *, indexed=False):
    d = run.OUT / f"case{index:02}"
    d.mkdir()
    (d / "graph.json").write_bytes(graph)
    model = row["model"]
    if not re.fullmatch(r"\w+", model) or model not in json.loads(graph)["models"]:
        raise ValueError(model)
    excluded = row["exclusions"]
    pending = ",".join(x for x in excluded.split(",") if x.startswith("refines@")) or "-"
    if pending != row["pending_refinements"] or row["safety_scope"] != (
            "full" if excluded == "-" else "projected"):
        raise ValueError(("scope drift", index))
    record = dict(id=index, entry=row["entry"], model=model, scope=row["safety_scope"],
                  excluded=excluded, pending=pending)
    values = {"scope": coverage(excluded)}
    template = "Bound"
    for module, field in zip(run.LIMITS, ("search_ms", "replay_ms", "audit_ms"), strict=True):
        start = time.monotonic()
        selected = "Indexed" if indexed and template == "Bound" and module != "Audit" else template
        if selected == "Indexed" and module == "Replay" and 256 < record["states"] <= 768:
            error = pieces.replay(d, model, values["scope"], record["states"])
        else:
            error = run.check(d, module, model, selected, values)
        record[field] = round(1000 * (time.monotonic() - start))
        if error:
            if error[0] == "refused":
                template = "Refused"
                continue
            record["outcome"], record["detail"] = error
            return record
        if module == "Witness":
            w = json.loads((d / "candidate.json").read_text())
            if w["failure"] is not None:
                indexed = False  # Use the original trace verifier.
            positions = ",".join(f"{k}@{i}" for k, i in w["omitted"]) or "-"
            if positions != ",".join(x.partition(":")[0] for x in excluded.split(",")):
                raise ValueError(("omission drift", index))
            claim, values["claim"], values["proof"] = statement(w)
            values["size"] = str(len(w["states"]))
            record["states"] = len(w["states"])
    times = re.findall(r"^time: (\d+)ms$", (d / "Replay.log").read_text(), re.M)
    if template == "Refused":
        record.update(outcome="refused", detail="canonical match admission", claim="matchGap",
                      proof_ms=times[0])
        return record
    record["proof_ms"], record["controls_ms"] = times
    if (d / "Subject.lean").exists():
        record["proof_ms"] = int(record["proof_ms"]) + pieces.proof_ms(d, record["states"])
    record["claim"] = claim
    record["outcome"] = "safe" if w["failure"] is None else "violation"
    record["detail"] = "-" if w["failure"] is None else json.dumps(w["failure"], separators=(",", ":"))
    return record


def main(*, expand=False):
    rows = run.table("../census/unified/unified.tsv")
    jobs = [(i, r) for i, r in enumerate(rows) if int(r["starts"])]
    if len(rows) != 294 or len(jobs) != 84 or len({(r["entry"], r["model"]) for _, r in jobs}) != 84:
        raise ValueError("canonical cohort drift")
    graphs = run.export()
    previous = {(r["entry"], r["model"]): r
                for r in run.table("canonical.tsv") if r["outcome"] in ("safe", "violation")}
    counts = Counter()
    with (run.OUT / "canonical.tsv").open("x") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, restval="-", delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for i, row in jobs:
            retry = expand and row["finite_attempt"] == "resource"
            result = attempt(i, row, graphs[row["entry"]], indexed=retry)
            key = row["entry"], row["model"]
            if key in previous and all(str(result.get(k)) == previous[key][k]
                                       for k in ("outcome", "states", "scope", "excluded", "detail")):
                del previous[key]
            writer.writerow(result)
            f.flush()
            counts[result["outcome"]] += 1
            print(i, *key, result["outcome"], result["detail"], flush=True)
    print(counts)
    if previous or counts["failed"]:
        raise ValueError(("regression or failed job", list(previous)))


if __name__ == "__main__":
    main()

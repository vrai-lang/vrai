"""Replay the Wave 3 cohort using only P1's canonical reader."""
import csv
import json
import re
import runpy
import time
from collections import Counter

import run

coverage = runpy.run_path(str(run.HERE.parent / "canonical/jobs.py"))["coverage"]
FIELDS = [*run.FIELDS[:5], "pending", "claim", *run.FIELDS[5:]]


def statement(witness):
    if witness["policy"] == "expanded-match-table/1":
        return "TableResult", "TableResult subject model scope witness", "table"
    if witness["policy"] != "canonical-finite/1":
        raise ValueError("unknown finite policy")
    if witness["failure"] is None:
        return "Safe", "Safe subject model scope", "canonical"
    return ("Violation", "Violation subject model scope witness.states (witness.failure.getD .deadlock)",
            "canonical")


def attempt(index, row, graph):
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
        error = run.check(d, module, model, template, values)
        record[field] = round(1000 * (time.monotonic() - start))
        if error:
            if error[0] == "refused":
                template = "Refused"
                continue
            record["outcome"], record["detail"] = error
            return record
        if module == "Witness":
            w = json.loads((d / "candidate.json").read_text())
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
    record["claim"] = claim
    record["outcome"] = "safe" if w["failure"] is None else "violation"
    record["detail"] = "-" if w["failure"] is None else json.dumps(w["failure"], separators=(",", ":"))
    return record


def compose_tables():
    """Require Phase A match elaboration to preserve the entire selected context."""
    rows = run.table(run.OUT / "canonical.tsv")
    if len(rows) != 84:
        raise ValueError("incomplete canonical ledger")
    # This postcondition runs after search and replay. Protect the exact
    # graph-bound conclusions, including the former context-only PCR row.
    reference = run.table("canonical.tsv")
    for old, row in zip(reference, rows, strict=True):
        if (old["entry"], old["model"]) != (row["entry"], row["model"]):
            raise ValueError(("selection drift", row["id"]))
        if old["claim"] != "-" and any(old[k] != row[k] for k in FIELDS[:10]):
            raise ValueError(("claim drift", row["id"]))
        if row["claim"] != "TableResult":
            continue
        d = run.OUT / f"case{int(row['id']):02}"
        for module in ("TableBridge", "TableAudit"):
            if error := run.check(d, module, row["model"]):
                raise ValueError((d, module, error))
        print("composed", row["entry"], row["model"], flush=True)


def main():
    rows = run.table("../census/unified/unified.tsv")
    jobs = [(i, r) for i, r in enumerate(rows) if int(r["starts"])]
    if len(rows) != 294 or len(jobs) != 84 or len({(r["entry"], r["model"]) for _, r in jobs}) != 84:
        raise ValueError("canonical cohort drift")
    graphs = run.export()
    previous = {(r["entry"], r["model"]): r for path in ("match.tsv", "phase-a.tsv")
                for r in run.table(path) if r["outcome"] in ("safe", "violation")}
    counts = Counter()
    with (run.OUT / "canonical.tsv").open("x") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, restval="-", delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for i, row in jobs:
            result = attempt(i, row, graphs[row["entry"]])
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

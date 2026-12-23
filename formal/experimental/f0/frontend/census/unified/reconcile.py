"""Reconcile the two graph-bound ledgers, preserving distinct theorem families."""
from collections import Counter
import csv
import json
from pathlib import Path
import re
import sys

from join import index
from unify import FINITE, HERE, TIMES, key, read

# Keep the source cohort and Wave 3 diagnostics required by the earlier
# loader and phase-a recipes. Do not consume any earlier union verdict.
SOURCE = """entry model stage reason exclusions safety_scope temporal_request
            independent_replay independent_replay_ms starts pending_refinements
            graph_load finite_detail""".split()
CLAIMS = {("Safe", "safe"), ("Violation", "violation"), ("TableResult", "safe"),
          ("matchGap", "refused"), ("-", "unsupported"), ("-", "resource")}


def reconcile(row, induction, finite):
    identity = key(row)
    base = {field: row[field] for field in SOURCE}
    result = dict(base, canonical_starts="-", induction_outcome="not loaded", induction_input="-",
                  induction_ms="-", finite_attempt="not loaded", finite_claim="-",
                  finite_closure_outcome="-", finite_refutation_outcome="-",
                  table_result_outcome="-", overlap="-", distinct_canonical_outcome="-",
                  distinct_graph_bound_outcome="-", finite_case="-", bound_detail="-",
                  finite_states="-", **{"finite_" + t: "-" for t in TIMES})
    loaded = int(row["starts"]) > 0
    if (loaded != (row["stage"] in ("loaded", "admitted")) or
            loaded != (induction is not None) or loaded != (finite is not None)):
        raise ValueError(("coverage drift", identity))
    if not loaded:
        return result

    exclusions = row["exclusions"]
    settings = exclusions.split(",")
    pending = ",".join(x for x in settings if x.startswith("refines@")) or "-"
    scope = "full" if exclusions == "-" else "projected"
    temporal = "excluded" if any(x.startswith("properties@") for x in settings) else "none"
    if (identity != key(induction) or identity != key(finite)
            or exclusions != induction["exclusions"] or exclusions != finite["excluded"]
            or scope != row["safety_scope"] or scope != finite["scope"]
            or pending != row["pending_refinements"] or pending != finite["pending"]
            or temporal != row["temporal_request"]):
        raise ValueError(("selection mismatch", identity))

    claim, outcome = finite["claim"], finite["outcome"]
    status, strategy = induction["outcome"], induction["selection"]
    proved = status == "proved"
    trace = row["independent_replay"] == "violation"
    if (proved or outcome == "safe") and (trace or outcome == "violation"):
        raise ValueError(("safety conflict", identity))
    if (claim, outcome) not in CLAIMS:
        raise ValueError(("invalid finite claim", identity, claim, outcome))
    refused = claim == "matchGap"
    attempted = strategy in ("map", "tuple", "dispatch")
    if (induction["canonical_starts"] != ("0" if refused else row["starts"])
            or (refused and (strategy != "gap: match admission" or status != strategy))
            or (not refused and not attempted and (strategy != "unsupported" or status != strategy))
            or (attempted and status not in ("proved", "unresolved"))
            or attempted != induction["proof_ms"].isdigit()):
        raise ValueError(("induction drift", identity))
    if claim != "-" and not all(finite[t].isdigit() for t in ("proof_ms", "audit_ms")):
        raise ValueError(("missing replay evidence", identity))
    if outcome in ("safe", "violation") and not all(finite[t].isdigit() for t in ("states", "controls_ms")):
        raise ValueError(("missing controls", identity))

    # The historical independent trace is a consistency check only.
    # TableResult has its own evaluation relation, even with an identical frame.
    canonical = "safe" if proved or claim == "Safe" else "violation" if claim == "Violation" else "-"
    table = claim == "TableResult"
    overlap = "-"
    if proved and outcome == "safe":
        overlap = "canonical+table" if table else "canonical+closure"
    elif trace and outcome == "violation":
        overlap = "two replays"
    result.update(canonical_starts=induction["canonical_starts"],
                  induction_outcome="canonical" if proved else status, induction_input=strategy,
                  induction_ms=induction["proof_ms"], finite_attempt="table safe" if table else outcome,
                  finite_claim=claim, finite_closure_outcome=scope + " safe" if claim == "Safe" else "-",
                  finite_refutation_outcome=scope + " violation" if claim == "Violation" else "-",
                  table_result_outcome=scope + " safe" if table else "-", overlap=overlap,
                  distinct_canonical_outcome=canonical,
                  distinct_graph_bound_outcome="safe" if table else canonical,
                  finite_case=finite["id"], bound_detail=finite["detail"], finite_states=finite["states"],
                  **{"finite_" + t: finite[t] for t in TIMES})
    return result


def audit(path, roots):
    text = path.read_text()
    for root in roots:
        name = re.escape(root)
        axioms = re.findall(rf"^(?:AUDIT )?{name}:? \[(.*?)\]$", text, re.M)
        clean = re.findall(rf"^{name}: \d+ constants \(0 banned\), \d+ imports \(0 banned\)$", text, re.M)
        if (len(axioms) != 1 or len(clean) != 1 or
                set(axioms[0].split(", ")) - {"", "propext", "Classical.choice", "Quot.sound"}):
            raise ValueError(("missing or unclean audit", path, root))


def check_witness(job, witness):
    # The audited candidate records the policy that selected the Lean
    # conclusion. A success flag alone cannot distinguish the two families.
    policy = witness["policy"]
    failure = witness["failure"]
    if policy == "expanded-match-table/1" and failure is None:
        expected = "TableResult"
    elif policy == "canonical-finite/1":
        expected = "Safe" if failure is None else "Violation"
    else:
        raise ValueError(("unknown witness", key(job)))
    omitted = ",".join(f"{k}@{i}" for k, i in witness["omitted"]) or "-"
    if (job["claim"] != expected or int(job["states"]) != len(witness["states"])
            or omitted != ",".join(x.partition(":")[0] for x in job["excluded"].split(","))
            or (failure is not None and json.loads(job["detail"]) != failure)):
        raise ValueError(("witness mismatch", key(job)))


def publish(source: Path, induction: Path, finite: Path, dest: Path):
    rows = read(source)
    ids = list(map(key, rows))
    if len(set(ids)) != 294 or ids != list(map(key, read(HERE.parents[2] / "census/models.tsv"))):
        raise ValueError("identity drift")
    files = read(HERE.parents[2] / "census/files.tsv")
    expected = {f["entry"]: int(f["models"]) for f in files}
    if len(expected) != 166 or Counter(r["entry"] for r in rows) != Counter(expected):
        raise ValueError("per-file model count drift")
    loaded = [key(r) for r in rows if int(r["starts"])]
    if len(loaded) != 84 or sum(r["pending_refinements"].count("refines@") for r in rows) != 25:
        raise ValueError("cohort drift")
    symbolic = index(induction / "induction.tsv", loaded)
    jobs = index(finite / "canonical.tsv", loaded)
    prior_proofs = index(HERE.parent / "induction/induction.tsv", loaded)
    prior_jobs = index(FINITE / "canonical.tsv", loaded)
    joined, proofs = [], []
    for i, row in enumerate(rows):
        k = key(row)
        result = reconcile(row, symbolic.get(k), jobs.get(k))
        joined.append(result)
        if k not in jobs:
            continue
        if any(symbolic[k][f] != prior_proofs[k][f] for f in ("outcome", "selection")):
            raise ValueError(("induction regression", k))
        if jobs[k]["claim"] != prior_jobs[k]["claim"]:
            raise ValueError(("finite claim drift", k))
        if result["finite_case"] != str(i):
            raise ValueError(("crossed finite case", k))
        if result["induction_outcome"] == "canonical":
            proofs.append(f"Proof{i}.safe")
        claim = result["finite_claim"]
        case = finite / f"case{i:02}"
        if claim != "-":
            roots = ["Job.refused"] if claim == "matchGap" else ["Job.verified", "Job.rejects", "Job.size"]
            audit(case / "Audit.log", roots)
        if claim in {"Safe", "Violation", "TableResult"}:
            check_witness(jobs[k], json.loads((case / "candidate.json").read_text()))
        if claim == "TableResult":
            audit(case / "TableAudit.log", ["Job.composed"])
    audit(induction / "InspectInduction.log", proofs)
    for field in ("induction_outcome", "finite_attempt", "overlap", "table_result_outcome",
                  "distinct_canonical_outcome", "distinct_graph_bound_outcome"):
        print(field, Counter(r[field] for r in joined))
    with dest.open("x") as f:
        writer = csv.DictWriter(f, list(joined[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(joined)


if __name__ == "__main__":
    publish(*map(Path, sys.argv[1:]))

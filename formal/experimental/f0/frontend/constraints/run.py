"""Search, kernel replay and audit for the constrained corpus models.

usage: run.py BASE LEAN DUMP OUT [MODEL ...]

The cohort is the entry and model columns of constraints.tsv. Nothing else in
that file is read here. A model without a verdict keeps a row with the reason.
BASE holds compiled modules in lib/. OUT is a fresh directory. Each stage is a
separate Lean process. A verdict is recorded only after the claim and its audit
both pass, and nothing here reads a model's `expect` setting.
"""
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
FIELDS = "entry model scope omitted constraints outcome failure reason states groups roots seconds".split()
LIMIT = 5000  # states
GROUP = 16
WORKERS = int(os.environ.get("CONSTRAINT_WORKERS", "4"))
HEAD = """namespace Job
open F0.Constrained SourceSem
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
"""


class Refused(Exception):
    pass


def lean(base, binary, d, module, *, run=(), limit=300):
    """Compile one module, or run it when arguments are given."""
    args = [binary, "-j1", "-s65536", "-M14336", "-DwarningAsError=true"]
    args += ["--run", base / "lib" / (module + ".lean"), *run] if run else [
        "-o", module + ".olean", module + ".lean"]
    log = d / (module + ".log")
    with log.open("wb") as f:
        result = subprocess.run(args, cwd=d, env=dict(os.environ, LEAN_PATH=f"{d}:{base}/lib"),
                                stdout=f, stderr=subprocess.STDOUT, timeout=limit)
    text = log.read_text(errors="replace")
    if result.returncode:
        why = text.strip().removeprefix("uncaught exception: ")
        raise Refused(why if run else f"FAILED {module}: {why[:300]}")
    return text


def lean_list(settings):
    return "[" + ", ".join(f'("{k}", {i})' for k, i in settings) + "]"


def modules(model, witness):
    """The proof modules for one witness. Only the kernel decides if they hold."""
    omitted, constraints = witness["omitted"], witness["constraints"]
    if not all(re.fullmatch(r"\w+", x) for x in [model, *(k for k, _ in omitted + constraints)]):
        raise ValueError(model)
    scope = f".projected {lean_list(omitted)} []" if omitted else ".full"
    if omitted:
        (k, i), *rest = omitted
        claim, full = f'(.Projected ("{k}", {i}) {lean_list(rest)})', "nofun"
    else:
        claim, full = ".Full", "fun _ => ⟨rfl,rfl,rfl⟩"
    subject = f"""import ConstraintData
{HEAD}def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {scope}
def witness : F0.Constrained.Witness := constrainedWitness%
end Job
"""
    parts = {}
    if witness["failure"] is None:
        n = len(witness["states"])
        parts["Base"] = ("theorem first : F0.Constrained.base subject model scope witness "
                         "constrainedStarts% = true := by decide +kernel")
        for k in range(n):
            parts[f"Part{k}"] = (f"theorem part{k} : group subject model witness.states {k} "
                                 f"(constrainedHints% {k}) = true := by decide +kernel")
        steps = "\n".join(f"theorem upto{k + 1} : Upto subject model witness.states {k + 1} := "
                          f"Upto.next {f'upto{k}' if k else 'Upto.zero'} part{k}" for k in range(n))
        outcome = ".safe"
        proof = f"{steps}\ntheorem result : SafeC subject model scope := closure first upto{n} rfl"
        engine = "``F0.Constrained.closure, ``F0.Constrained.invariants"
    else:
        parts["Trace"] = ("theorem replay : F0.Constrained.trace subject model scope witness = true "
                          ":= by decide +kernel")
        outcome = "(.violation witness.states.flatten (witness.failure.getD .deadlock))"
        proof = ("theorem result : ViolationC subject model scope witness.states.flatten "
                 "(witness.failure.getD .deadlock) := violation replay rfl")
        engine = "``F0.Constrained.violation"
    imports = "\n".join(f"import {m}" for m in parts)
    claimed = f"""{imports}
import SourceConstraints
{HEAD}{proof}
def context := (F0.Constrained.read subject model).toOption.get (by decide +kernel)
theorem verified : SourceDraft.ClaimC subject model {claim} witness.constraints
    context.base.plan.pending {outcome} :=
  SourceDraft.fromConstrained (c := context) (coverage := scope) ⟨rfl,rfl⟩ rfl rfl rfl rfl
    ({full}) (List.cons_ne_nil _ _) rfl result
end Job
"""
    stated = outcome.replace("witness.", "Job.witness.")
    audit = f"""import Claim
import ConstraintAudit
-- The published statement, spelled out again for the source of this case.
example : Job.subject = (inputGraph% "graph.json") := rfl
example : SourceDraft.ClaimC Job.subject "{model}" {claim} {lean_list(constraints)}
    Job.context.base.plan.pending {stated} := Job.verified
open Lean in
run_cmd do
  unless (← IO.FS.readFile "candidate.json") == (toJson Job.witness).compress do
    throwError "witness log drift"
  for root in [``Job.result, ``Job.verified] do
    auditConstrained root [``F0.Constrained.read, ``F0.Constrained.diagnostic, {engine}]
"""
    sources = {m: f"import Subject\n{HEAD}{body}\nend Job\n" for m, body in parts.items()}
    return subject, sources, claimed, audit


def attempt(base, binary, out, entry, model, graph):
    start = time.monotonic()
    d = out / f"{Path(entry).stem}-{model}"
    d.mkdir()
    (d / "graph.json").write_bytes(graph)
    lean(base, binary, d, "ConstraintSearch", run=(model, str(LIMIT), str(GROUP)), limit=100)
    witness = json.loads((d / "candidate.json").read_text())
    subject, parts, claim, audit = modules(model, witness)
    for name, text in {"Subject": subject, **parts, "Claim": claim, "Audit": audit}.items():
        (d / (name + ".lean")).write_text(text)
    lean(base, binary, d, "Subject")
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(lambda m: lean(base, binary, d, m), parts))
    lean(base, binary, d, "Claim")
    roots = len(re.findall(r"AUDIT ", lean(base, binary, d, "Audit")))
    if roots != 2:
        raise Refused(f"FAILED audit of {roots} roots")
    show = lambda xs: ",".join(f"{k}@{i}" for k, i in xs) or "-"
    return dict(entry=entry, model=model, scope="Projected" if witness["omitted"] else "Full",
                omitted=show(witness["omitted"]), constraints=show(witness["constraints"]),
                outcome="Safe" if witness["failure"] is None else "Violation",
                failure="-" if witness["failure"] is None else json.dumps(
                    witness["failure"], separators=(",", ":")),
                reason="-", states=sum(map(len, witness["states"])), groups=len(witness["states"]),
                roots=roots, seconds=round(time.monotonic() - start))


def graphs(dump, entries):
    with (HERE / "../../census/files.tsv").open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if r["entry"] in entries]
    data = subprocess.check_output([dump, *(r["entry"] for r in rows)], cwd=ROOT, timeout=90)
    result = {}
    for r, line in zip(rows, data.splitlines(), strict=True):
        if (hashlib.sha256((ROOT / r["entry"]).read_bytes()).hexdigest() != r["source_sha256"]
                or hashlib.sha256(line).hexdigest() != r["graph_sha256"]):
            raise ValueError(f"source or graph drift: {r['entry']}")
        result[r["entry"]] = line
    return result


def main():
    base, binary, dump, out = (Path(x).absolute() for x in sys.argv[1:5])
    chosen = set(sys.argv[5:])
    with (HERE / "constraints.tsv").open() as f:
        cohort = [(r["entry"], r["model"]) for r in csv.DictReader(f, delimiter="\t")]
    out.mkdir(parents=True)
    data = graphs(dump, {entry for entry, _ in cohort})
    failed = 0
    with (out / "constraints.tsv").open("x") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, restval="-", delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for entry, model in cohort:
            if chosen and model not in chosen:
                continue
            try:
                row = attempt(base, binary, out, entry, model, data[entry])
            except (Refused, subprocess.TimeoutExpired) as e:
                why = "FAILED timeout" if isinstance(e, subprocess.TimeoutExpired) else str(e)
                failed += why.startswith("FAILED")
                row = dict(entry=entry, model=model, outcome="none", reason=" ".join(why.split()))
            writer.writerow(row)
            f.flush()
            print(*row.values(), flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

"""Check induction on the pinned loaded cohort without a secondary reader."""
from collections import Counter
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "canonical"))
from jobs import coverage, rows

HEADER = """import {module}
import CanonicalQuote
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 500
"""


def proof(job: str, name: str, scope: str, selection: str) -> str:
    args = f'subject {json.dumps(name)}'
    if selection in ("scatter", "timer"):
        family = selection.capitalize()
        module = f"Tuple{family}Proof"
        hint = f"def layout := (TupleProof.{family}.proposeLayout context).get (by decide +kernel)"
        tactic = f"apply TupleProof.{family}.establish (l := layout) bound\n  {selection}_bridge"
    else:
        module = "CanonicalInduction"
        hint = ""
        tactic = f"apply TupleProof.liftCanonical bound\n  canonical_{selection} context"
    return HEADER.format(module=module) + f"""
namespace {job}
def subject : Surface.Graph := inputGraph% "{job}.json"
def context := (F0.Canonical.read {args}).toOption.get (by decide +kernel)
theorem bound : F0.Canonical.Bound {args} {scope} context := by
  exact ⟨rfl, by decide +kernel⟩
{hint}
#time theorem safe : F0.Canonical.Safe {args} {scope} := by
  {tactic}
end {job}
"""


def run(out: Path, lean: Path) -> None:
    def compile_job(name: str) -> str:
        logfile = out / f"{name}.log"
        with logfile.open("w") as log:
            result = subprocess.run([lean, "-j1", "-s65536", "-M4096", "-DwarningAsError=true",
                                     "-o", f"lib/{name}.olean", f"{name}.lean"], cwd=out,
                                    env=dict(os.environ, LEAN_PATH=str(out / "lib")),
                                    stdout=log, stderr=subprocess.STDOUT, timeout=120)
        text = logfile.read_text()
        errors = [line for line in text.splitlines() if "error:" in line or "error(" in line]
        if result.returncode and not (result.returncode == 1 and name.startswith("Proof")
                                      and errors and all("error: omega could not prove" in e for e in errors)):
            raise RuntimeError(logfile)
        return text

    graphs = {}
    files = rows(HERE.parents[2] / "census/files.tsv")
    for r, line in zip(files, (out / "graphs").read_bytes().splitlines(), strict=True):
        if sha256(line).hexdigest() != r["graph_sha256"] or json.loads(line)["entry"] != r["entry"]:
            raise ValueError(r["entry"])
        graphs[r["entry"]] = line
    scan = {}
    for line in (out / "CanonicalSelect.log").read_text().splitlines():
        if line.startswith("ROW\t"):
            _, path, name, *result = line.split("\t")
            scan[path, name] = result
    cohort = rows(HERE.parent / "unified/unified.tsv")
    if len(files) != 166 or len(scan) != 294 or set(scan) != {(r["entry"], r["model"]) for r in cohort}:
        raise ValueError("cohort drift")
    report, proofs = [], []
    for i, row in enumerate(cohort):
        if not int(row["starts"]):
            continue
        path, name = row["entry"], row["model"]
        selection, count, excluded, layouts = scan[path, name]
        if count != "0" and (count, excluded) != (row["starts"], row["exclusions"]):
            raise ValueError(f"canonical metadata drift {path} {name}")
        if count == "0" and selection != "gap: match admission":
            raise ValueError(f"unexpected read refusal {path} {name}")
        outcome, ms = selection, "-"
        if selection in ("tuple", "map", "dispatch", "scatter", "timer"):
            job = f"Proof{i}"
            (out / f"{job}.json").write_bytes(graphs[path])
            (out / f"{job}.lean").write_text(proof(job, name, coverage(row["exclusions"]), selection))
            log = compile_job(job)
            ms = re.findall(r"time: (\d+)ms", log)[-1]
            if "omega could not prove" in log:
                outcome = "unresolved"
            else:
                outcome = "proved"
                proofs.append(job)
            print(job, path, name, outcome, ms, flush=True)
        if row["induction_outcome"] == "canonical" and outcome != "proved":
            raise ValueError(f"regression {path} {name}")
        report.append([path, name, count, row["exclusions"], layouts, selection, outcome, ms])
    if len(report) != 84:
        raise ValueError("loaded cohort drift")
    imports = "".join(f"import {job}\n" for job in proofs)
    roots = ",".join(f"``{job}.safe" for job in proofs)
    (out / "InspectInduction.lean").write_text(imports + (HERE / "Audit.lean.in").read_text().replace("@roots@", roots))
    compile_job("InspectInduction")
    with (out / "induction.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["entry", "model", "canonical_starts", "exclusions", "available_layouts", "selection", "outcome", "proof_ms"])
        w.writerows(report)
    print(Counter(r[-2] for r in report))


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))

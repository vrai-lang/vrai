"""Experimental replay of Spock's rankings against v1.1. No ledger output."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(HERE.parent / "cli"))
import check  # noqa: E402

HEADER = check.HEAD + "open F0.V11.FairRank\n"
SUBJECT = """
def graph : Surface.Graph := inputGraph% "graph.json"
def model := {model}
def c : FairContext := fair% "graph.json" {model}
def props : TemporalContext := temporal% "graph.json" {model}
def t : Tree := tree% "cert.json"
noncomputable def evidence : Evidence := evidence% "evidence.json"
noncomputable def test := accepts c evidence t
theorem bound : BoundF graph model c.program.scope c := ⟨kernel_rfl%, rfl⟩
theorem starts : c.program.starts.all t.has = true := kernel_rfl%
theorem opens : opensAll c.whole = true := kernel_rfl%
"""
RESULT = """
theorem certified : SafeF graph model c.program.scope (c.judged.map (·.refined.at_)) :=
  FairRank.sound bound kernel_rfl% kernel_rfl% starts opens part
theorem temporal : SafeT graph model c.program.scope [] :=
  (safeT_nil (c := props) ⟨kernel_rfl%, kernel_rfl%⟩).mpr (safeR_of_safeF certified)

open FairRefineStatementV11
def outcome := Outcome.holds [] (c.judged.map (·.refined.at_))
def fairs : Fairs := ⟨c.standings, c.model.instances, c.model.vacant⟩
def listingOf : Option Listing :=
  match prepare graph model with
  | .ok (plan, _) => (listing plan model).toOption.join
  | _ => none
theorem result : FairRefineStatementV11.Claim graph model (StepStatementV11.scopeOf omitted) [] listingOf c.base.standings
    fairs (FairRefineStatementV11.pendingOf graph model outcome) props.standings outcome :=
  FairRefineStatementV11.claim (coverage := c.program.scope) kernel_rfl% ⟨temporal, certified⟩
"""
AUDIT = """
example : graph = (inputGraph% "graph.json") := rfl
example : c.judged.isEmpty = false := kernel_rfl%
example : FairRefineStatementV11.pendingOf graph model outcome = [] := kernel_rfl%
#eval auditFast `Job.result [``FairRefineStatementV11.claim, ``F0.V11.readF, ``F0.V11.safety_all,
  ``F0.V11.Empty.fine_sound, ``F0.V11.goes_on_sound] "result"
"""


def compile_one(lean: Path, lib: Path, job: Path, name: str, source: str) -> None:
    (job / f"{name}.lean").write_text(source)
    log = job / f"{name}.log"
    try:
        check.compile_module(lean, lib, job, name)
    except check.Refusal:
        print(log.read_text()[:3000], file=sys.stderr)
        raise


def propose(lean: Path, lib: Path, job: Path, source: Path, model: str, mode: str = "") -> None:
    log = job / ((mode or "propose") + ".log")
    args = [mode, model] if mode else [model]
    code, _ = check.limited(
        [lean, "-j1", "-s65536", f"-M{check.JOB_MEMORY}", "--run", source, *args],
        check.JOB_SECONDS, 20 * check.JOB_SECONDS, log, job,
        {"LEAN_PATH": os.pathsep.join(map(str, (lib, job)))}, check.JOB_MEMORY)
    if code:
        raise check.Refusal(log.read_text()[:2000] or f"{source.name} stopped ({code})")


def replay(lean: Path, lib: Path, job: Path, model: str, omitted: list[tuple[str, int]]) -> None:
    data = ("import FairRankQuote\nimport CanonicalQuote\nimport FairRefineStatementV11\n" +
            HEADER + SUBJECT.format(model=json.dumps(model, ensure_ascii=False)))
    slots = ", ".join(f"({json.dumps(k)}, {n})" for k, n in omitted)
    data += f"def omitted : List SourceDraft.Setting := [{slots}]\n"
    replay_parts(lean, lib, job, data, RESULT, AUDIT)


def replay_parts(lean: Path, lib: Path, job: Path, data: str, result: str, audit: str) -> None:
    states = len(json.loads((job / "cert.json").read_bytes())["states"])
    # Only the division of kernel work depends on size. Keep the CLI's depth and per-process limits.
    depth = min(check.DEPTH, (states // 32).bit_length())
    for d in range(1, depth + 1):
        for path in check.turns(d):
            data += f"def t{path} : Tree := t{path[:-1]}.sub [{path[-1]}]\n"
    print(f"kernel checking {states} states in {2**depth} parts", flush=True)
    compile_one(lean, lib, job, "Data", data)
    join = ""
    for path in check.turns(depth):
        name = "Part" + path
        proof = f"theorem part{path} : EachState test t{path} := (kernel_rfl% : t{path}.every test = true)\n"
        compile_one(lean, lib, job, name, "import Data\n" + HEADER + proof)
        join += f"import {name}\n"
    join += HEADER
    for d in reversed(range(depth)):
        for path in check.turns(d):
            join += (f"theorem part{path} : EachState test t{path} := branch (t := t{path}) "
                     f"part{path}0 kernel_rfl% part{path}1\n")
    compile_one(lean, lib, job, "Result", join + result)
    compile_one(lean, lib, job, "Audit", "import Result\nimport V11FastAudit\n" + HEADER + audit)
    print((job / "Audit.log").read_text().strip())


def prove(lib: Path, job: Path, spock: Path, dump: Path, entry: str, model: str) -> None:
    lean = check.compiler()
    job.mkdir(parents=True)
    for name in ("FairRank", "FairRankQuote"):
        compile_one(lean, lib, job, name, (HERE / f"{name}.lean").read_text())
    with (job / "graph.json").open("wb") as graph:
        subprocess.run([dump, entry], cwd=ROOT, check=True, stdout=graph)
    propose(lean, lib, job, HERE / "Propose.lean", model, "plan")
    plan = json.loads((job / "plan.json").read_bytes())
    for index in plan["requests"]:
        cmd = [spock, "check", entry, "--model", model, "--no-cache", "--certificate",
               job / f"engine-{index}.json", "--refinement", str(index)]
        subprocess.run(cmd, cwd=ROOT, check=True)
    propose(lean, lib, job, HERE / "Propose.lean", model, "propose")
    replay(lean, lib, job, model, plan["omitted"])
    print(f"experimental, uncounted: {entry}::{model} requests {plan['requests']} omitted {plan['omitted']}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental-fair-rank", action="store_true", required=True)
    for name in ("lib", "job", "spock", "dump"):
        parser.add_argument(name, type=Path)
    parser.add_argument("source")
    parser.add_argument("model")
    args = parser.parse_args()
    try:
        prove(args.lib.resolve(), args.job.resolve(), args.spock.resolve(), args.dump.resolve(), args.source, args.model)
    except (check.Refusal, subprocess.CalledProcessError) as error:
        sys.exit(f"no proof: {error}")


if __name__ == "__main__":
    main()

"""Experimental, uncounted symbolic proof of weak fair refinement by a declared ranking."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import NamedTuple

import declared

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(HERE.parent / "cli"))
import check  # noqa: E402

READING = """def fairAt : Context → FairContext := fairReadingAt%
def fair : FairContext := fairAt (Sym.RankedMap.loaded context place)
def links : List (Case Unit) := sym% "sym.json" "links"
"""
REQUEST = """def refined{i} : Refined := fairMap% {i}
def map{i} : MapCert := sym% "sym.json" "map{i}"
"""
BOUND = """theorem after_load (p : Context) (base : readC subject model = .ok p) :
    WithinRank.read subject model = some (fairAt p) := by
  rewrite [WithinRank.read, F0.V11.readR, readS, base]
  exact kernel_rfl%
theorem free : fair.base.steps.properties = [] := kernel_rfl%
"""
# Match loaded_read exactly. Comparing with fair.base.steps.context here
# makes elaboration evaluate readC before the kernel checks the proof.
LOADED = """theorem underlying : readC subject model = .ok (Sym.RankedMap.loaded context place) :=
  Sym.RankedMap.loaded_read around starts
theorem reading : WithinRank.read subject model = some fair := after_load _ underlying
"""
RESULT = """
theorem connected : Sym.RankedMap.links context hint ranked fair.judged links = true := kernel_rfl%
theorem result : F0.V11.RankedMap.Claim subject model rankPlace% (fair.all.map (·.at_)) :=
  Sym.RankedMap.claim hint around same_scope starts steps from_source
    (Sym.live hint quots around same_scope starts steps from_source rfl ranks)
    reading rfl underlying free mapped connected
"""
AUDIT = """import Verify
import RankAudit

open F0.V11
example : Job.subject = (inputGraph% "graph.json") := rfl
example : Job.fair.judged.isEmpty = false := kernel_rfl%
#eval auditRank `Job.verified [] "ranking"
#eval auditSym `Job.result [``RankedMap.holds, ``Sym.RankedMap.check_sound, ``Sym.RankedMap.goal_sound,
  ``Sym.MapCheck.holds, ``Sym.live, ``rankedOf, ``Ranked.Owes.closed, ``Ranked.Owes.leads,
  ``Ranked.Owes.agrees, ``WithinRank.read] "result"
"""


class Candidate(NamedTuple):
    graph: dict
    name: str
    options: tuple[str, ...]
    budget: int
    declared: bool


def selection(build: Path, job: Path, graph: bytes, model: str) -> Candidate:
    """Use the CLI's automatic invariant, if available. Only the graph and name enter discovery."""
    with tempfile.TemporaryDirectory() as work:
        place = Path(work)
        (place / "graph.json").write_bytes(graph)
        cmd = [sys.executable, "-I", "-B", check.HERE / "induction.py", build,
               build / "bin", check.compiler(), model]
        env = {k: v for k, v in os.environ.items() if k not in ("SAMPLE", "JOBS")}
        code, _ = check.limited(cmd, check.DISCOVERY_SECONDS, check.DISCOVERY_TIMEOUT,
                                job / "discovery.log", place, env)
        if code:
            raise check.Refusal("discovery stopped")
        receipt = (place / "receipt.json").read_bytes()
        (job / "discovery.json").write_bytes(receipt)
        status = json.loads(receipt)["outcome"]
        if status == "proposed":
            found = json.loads((place / "proposal/proposal.json").read_bytes())
            options = tuple(x for x in found["options"] if not x.startswith(("edges=", "maps=")))
            return Candidate(found["hint_graph"], found["hint"], options, check.PROOF_SECONDS, False)
        if status == "violation":
            raise check.Refusal("the proposer found a violation")
    return declarations(graph, model)


def declarations(graph: bytes, model: str) -> Candidate:
    source = json.loads(graph)
    clauses, name = declared.split(source, model, *check.asserted(source, model))
    return Candidate(clauses, name, check.SETTINGS, check.ATTEMPT_SECONDS, True)


def write(program: Path, job: Path, args: list[str], name: str, output: str,
          inputs: dict[str, bytes]) -> float:
    log = job / f"{name}.log"
    with tempfile.TemporaryDirectory() as work:
        place = Path(work)
        for file, data in inputs.items():
            (place / file).write_bytes(data)
        code, cost = check.limited([program, *args], check.WRITER_SECONDS,
                                   20 * check.WRITER_SECONDS, log, place, {}, check.WRITER_MEMORY)
        check.spend(job, name, cost)
        if code:
            raise check.Refusal(f"{name} stopped ({code}): {log.read_text()[-1200:]}")
        (job / output).write_bytes((place / output).read_bytes())
    return cost["cpu_s"]


def export(job: Path, entry: str, model: str, dump: Path) -> bytes:
    job.mkdir(parents=True)
    graph = subprocess.check_output([dump, entry], cwd=ROOT)
    (job / "graph.json").write_bytes(graph)
    (job / "model").write_text(model)
    (job / "engine.json").write_text("null")
    return graph


def propose(build: Path, job: Path, entry: str, model: str, dump: Path) -> tuple[float, int]:
    graph = export(job, entry, model, dump)
    return certify(build, job, graph, model, selection(build, job, graph, model))


def certify(build: Path, job: Path, graph: bytes, model: str, candidate: Candidate, *, spec: bool = False) -> tuple[float, int]:
    invariant, other, options, budget, fallback = candidate
    prefix = ["declared"] if fallback else []
    if spec:
        prefix.append("spec")
    inputs = {"graph.json": graph, "asserted.json": json.dumps(invariant).encode()}
    args = ["graph.json", model, "asserted.json", other, "sym.json"]
    program = build / "bin/proposerankedmap"
    spent = write(program, job, [*prefix, *args, *options], "symhint", "sym.json", inputs)
    inputs["sym.json"] = (job / "sym.json").read_bytes()
    index = json.loads(inputs["sym.json"])["index"]
    cmd = [*prefix, "rank", *args, str(index), "rank.json", *options]
    return spent + write(program, job, cmd, "rankhint", "rank.json", inputs), budget


SPEC_RESULT = """
theorem connected : Sym.RankedMap.links context hint ranked fair.judged links = true := kernel_rfl%
theorem result : SpecRank.Proved subject model declaration fair :=
  Sym.RankedMap.spec hint quots around same_scope starts steps from_spec rfl ranks
    reading underlying free mapped connected
"""


def proof(job: Path, spec: bool = False) -> dict[str, tuple[set[str], str]]:
    cert = json.loads((job / "sym.json").read_bytes())
    rank = json.loads((job / "rank.json").read_bytes())
    count = len(cert["mapParts"])
    items = ", ".join(f"refined{i}" for i in range(count))
    bound = BOUND + f"theorem requests : fair.all = [{items}] := kernel_rfl%\n"
    definitions = check.SYM_RANKED
    if spec:
        bound += "theorem from_spec : SpecRank.read subject model = some declaration := kernel_rfl%\n"
        definitions = ("def declaration : SpecRank.Reading := specReading%\n"
                       "def ranked : Ranked := declaration.witness\n"
                       "def hint :" + definitions.split("def hint :", 1)[1])
    # Ranked replay compiles whole modules and needs no claims for split retries.
    modules, _ = check.symbolic_parts({"maps": True, "past": False}, cert, rank, bound)
    own = READING + "".join(REQUEST.format(i=i) for i in range(count))
    subject = (check.HERE / "SymSubject.lean").read_text()
    subject = "import RankedMapInput\n" + subject.replace(check.SYM_HINT, definitions + own)
    maps = ".nil"
    for i in reversed(range(count)):
        maps = f"(.cons map{i} mapped{i} {maps})"
    result = LOADED + f"theorem mapped : Mapped context hint place fair.all := requests.symm ▸ {maps}\n"
    result += SPEC_RESULT if spec else RESULT

    sources = {}
    for name, (needs, body) in modules.items():
        head = "".join(f"import {n}\n" for n in sorted(needs)) or subject
        if name == "Verify":
            if spec:
                body = body.split("theorem from_source :", 1)[0]
            body += result
        sources[name] = (needs, head + check.HEAD + "open F0.V11.Sym F0.V11.Loads\n" + body + "end Job\n")
    audit = AUDIT
    if spec:
        audit = audit.replace('#eval auditRank `Job.verified [] "ranking"', '').replace(
            "``Sym.live,", "``Sym.owes, ``SpecRank.read, ``SpecRank.transfer,")
    sources["Audit"] = ({"Verify"}, audit)
    return sources


def replay(lib: Path, job: Path, seconds: float, budget: int, *, spec: bool = False,
           settled: tuple[str, str] | None = None) -> None:
    lean = check.compiler()
    sources = proof(job, spec)
    if settled is not None:
        sources["Settled"] = ({"Verify"}, settled[0])
        del sources["Audit"]
        sources["SpecAudit"] = ({"Settled"}, settled[1])
    spent = [seconds]

    def compile_one(name: str) -> None:
        if sum(spent) > budget:
            raise check.Refusal(check.overspent(budget))
        (job / f"{name}.lean").write_text(sources[name][1])
        spent.append(check.compile_module(lean, lib, job, name))

    print(f"kernel checking {len(sources)} modules", flush=True)
    check.schedule({name: needs for name, (needs, _) in sources.items()}, compile_one, 1)
    if sum(spent) > budget:
        raise check.Refusal(check.overspent(budget))
    audit_log = "SpecAudit.log" if settled is not None else "Audit.log"
    print((job / audit_log).read_text().strip())
    print(f"total CPU seconds {sum(spent):.2f}")


def prove(build: Path, job: Path, dump: Path, entry: str, model: str) -> None:
    cpu, budget = propose(build, job, entry, model, dump)
    replay(build / "lib", job, cpu, budget)
    print(f"experimental, uncounted: {entry}::{model} all maps and weak fairness")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental-ranked-map", required=True, action="store_true")
    for name in ("build", "job", "dump"):
        parser.add_argument(name, type=Path)
    parser.add_argument("source")
    parser.add_argument("model")
    args = parser.parse_args()
    try:
        prove(args.build.resolve(), args.job.resolve(), args.dump.resolve(), args.source, args.model)
    except (check.Refusal, OSError, KeyError, MemoryError, subprocess.SubprocessError) as error:
        sys.exit(f"no proof: {error}")


if __name__ == "__main__":
    main()

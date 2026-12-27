"""Experimental constrained temporal replay. No CLI result or ledger entry is produced."""
from collections.abc import Callable
from dataclasses import dataclass
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cli"))
import check

RESPONSE = HERE.parent / "v11_response"
RESPONSE_MODULES = ("V11Response", "V11ResponseCert", "V11ResponseQuote", "V11ResponseSearch")
MODULES = ("V11Recurrence", "V11RecurrenceCert", "V11RecurrenceQuote", "RecurrenceEvidence", "V11RecurrenceSearch")
OPTIONS = """set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Recurrence
"""


@dataclass(frozen=True)
class Experiment:
    sources: dict[str, Path]
    proposer: str
    render: Callable[[str, list[str], int], dict[str, str]]
    controls: Path | None = None
    together: bool = False


def modules(model: str, key: str, count: int, response: bool, premise: str | None = None) -> dict[str, str]:
    """Replay the same three checks for each slice of the safety certificate."""
    pos, idx = map(int, key.split("."))
    name = json.dumps(model, ensure_ascii=False)
    depth = 0
    while count > 32 * 2**depth and depth < check.DEPTH:
        depth += 1
    leaves = check.turns(depth)
    parents = [p for d in reversed(range(depth)) for p in check.turns(d)]
    space = "Response" if response else "Recurrence"
    rule = (f'responses% "graph.json" {name} {pos} {idx} "responses-{key}.json"' if response else
            f'recurrence% "graph.json" {name} {pos} {idx}')
    reader = "Response.read" if response else "Recurrence.readRule"
    claims = "(rule.map Prod.fst)" if response else "rule"
    implicit = "(xs := rule)" if response else ""
    data = f"""import V11{space}Quote
{OPTIONS}
def graph : Surface.Graph := inputGraph% "graph.json"
def subject : ConfinedContext := confined% "graph.json" {name}
def rule := {rule}
def ways : Map Way := routes% "ways.json"
def place : Occurrence := ⟨{pos}, {idx}⟩
theorem source : BoundQ graph {name} subject.base.scope subject := ⟨kernel_rfl%, rfl⟩
theorem reading : {reader} graph {name} subject place = some {claims} := kernel_rfl%
"""
    for p in leaves:
        data += f'def t{p} : Tree := subtree% "cert.json" "{p}"\n'
    for p in parents:
        data += f'def v{p} : V := treeroot% "cert.json" "{p}"\n'
        data += f"def t{p} : Tree := .node t{p}0 v{p} t{p}1\n"
    data += "theorem starts : startsC subject.context t = true := kernel_rfl%\n"
    if premise is not None:
        data = "import RecurrenceDriver\n" + data
    result = {"Data": data}
    join = "".join(f"import Part{p}\n" for p in leaves) + OPTIONS
    predicates = {"safe": "goodC subject.context t", "good": f"{space}.row subject rule", "fair": "route subject ways"}
    if premise == "impossible":
        predicates["excludedAt"] = "RecurrenceStatementV11.excludes subject rule"
    for p in leaves:
        part = "import Data\n" + OPTIONS
        checks = {label: f"t{p}.every ({pred}) = true" for label, pred in predicates.items()}
        # Closure and the route to a fair loop both evaluate the transition.
        # Keep both equations in one reduction cache, then project the original proofs.
        if not response:
            safe, fair = checks.pop("safe"), checks.pop("fair")
            part += (f"private theorem moves{p} : {safe} ∧ {fair} := ⟨kernel_rfl%, kernel_rfl%⟩\n"
                     f"theorem safe{p} : {safe} := moves{p}.1\n"
                     f"theorem fair{p} : {fair} := moves{p}.2\n")
        for label, claim in checks.items():
            part += f"theorem {label}{p} : {claim} := kernel_rfl%\n"
        result["Part" + p] = part
    for p in parents:
        for label, pred in predicates.items():
            join += (f"theorem {label}{p} : EachState ({pred}) t{p} := "
                     f"EachState.node {label}{p}0 (kernel_rfl% : {pred} v{p} = true) {label}{p}1\n")
    result["Proof"] = join + f"""theorem verified : {space}.Claim graph {name} subject.base.scope place :=
  {space}.checked {implicit} (ways := ways) source reading ⟨rfl, rfl⟩ starts safe kernel_rfl% good fair
"""
    result["Audit"] = f"""import Proof
import V11Audit
#eval auditRoot `verified [`F0.V11.readQ, `F0.V11.{reader}, `F0.V11.{space}.checked] "verified"
"""
    if premise is not None:
        evidence = {
            "unknown": "True.intro",
            "witnessed": "⟨kernel_rfl%, RecurrenceStatementV11.witnessed rule kernel_rfl%⟩",
            "impossible": "RecurrenceStatementV11.excluded starts safe excludedAt",
        }[premise]
        result["Proof"] += f"""theorem certified : RecurrenceStatementV11.Claim graph {name} place
    (detailsAt% {pos} {idx}) .{premise} :=
  RecurrenceStatementV11.claim kernel_rfl% source reading verified ({evidence})
"""
        result["Audit"] = f"""import Proof
import Release
{OPTIONS}
example : RecurrenceStatementV11.Claim (inputGraph% "graph.json") modelName% ⟨{pos}, {idx}⟩
    (detailsAt% {pos} {idx}) .{premise} := certified
#eval show Lean.Elab.Command.CommandElabM Unit from do
  Release.stated `certified .recurrence
  Release.audit `certified (Release.roots .recurrence) []
  RecurrenceDriver.report ⟨{pos}, {idx}⟩ .{premise}
"""
    return result


RECURRENCE = Experiment(
    {m: HERE for m in MODULES}, "proposeRecurrence",
    lambda model, keys, n: modules(model, keys[0], n, False), HERE / "V11RecurrenceControls.lean")
RESPONSES = Experiment(
    RECURRENCE.sources | {m: RESPONSE for m in RESPONSE_MODULES}, "proposeResponses",
    lambda model, keys, n: modules(model, keys[0], n, True), RESPONSE / "V11ResponseControls.lean")


def run(lean: Path, lib: Path, job: Path, model: str, experiment: Experiment) -> str:
    spent = 0.0

    def compile_one(module: str, source: str) -> str:
        nonlocal spent
        (job / (module + ".lean")).write_text(source)
        log = job / (module + ".log")
        try:
            spent += check.compile_module(lean, lib, job, module)
        except check.Refusal:
            print(log.read_text()[:4096], flush=True)
            raise
        if spent > check.PROOF_SECONDS:
            raise check.Refusal(check.PROPOSAL_OVERSPENT)
        return log.read_text()

    name = json.dumps(model, ensure_ascii=False)
    imports = "\n".join(f"import {module}" for module in experiment.sources)
    log = compile_one("Propose", f"""{imports}
#eval F0.V11.Search.{experiment.proposer} "graph.json" {name}
""")
    print(log.strip(), flush=True)
    keys = [s.split()[1] for s in log.splitlines() if s.startswith("candidate ")]
    if not keys:
        return log.strip().splitlines()[-1]
    count = len(json.loads((job / "cert.json").read_bytes())["states"])
    batches = [keys] if experiment.together else [[k] for k in keys]
    for batch in batches:
        for module, source in experiment.render(model, batch, count).items():
            output = compile_one(module, source)
        print(output.strip(), flush=True)
        print(f"kernel checked {model} {', '.join(batch)}, {count} states, {spent:.2f} CPU seconds", flush=True)
    return "checked"


def replay(build: str, lean_path: str, dump: str, entry: str, models: tuple[str, ...],
           controls: bool = False, experiment: Experiment = RECURRENCE) -> dict[str, str]:
    lean = Path(lean_path).resolve()
    lib = Path(build).resolve() / "lib"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        sources = experiment.sources
        for module, folder in sources.items():
            shutil.copyfile(folder / (module + ".lean"), base / (module + ".lean"))
            try:
                check.compile_module(lean, lib, base, module)
            except check.Refusal:
                print((base / (module + ".log")).read_text()[:4096])
                raise
        graph = subprocess.check_output([dump, entry])
        if controls and experiment.controls:
            (base / "graph.json").write_bytes(graph)
            test = experiment.controls.stem
            shutil.copyfile(experiment.controls, base / experiment.controls.name)
            try:
                check.compile_module(lean, lib, base, test)
            except check.Refusal:
                print((base / (test + ".log")).read_text()[:4096])
                raise
        results = {}
        failures = []
        for index, model in enumerate(models):
            print(model, flush=True)
            job = base / str(index)
            job.mkdir()
            for module in sources:
                shutil.copyfile(base / (module + ".olean"), job / (module + ".olean"))
            (job / "graph.json").write_bytes(graph)
            try:
                results[model] = run(lean, lib, job, model, experiment)
            except (check.Refusal, subprocess.TimeoutExpired, MemoryError) as error:
                print(f"open {model}: {error}", flush=True)
                failures.append(model)
        if failures:
            raise SystemExit(f"failed to replay {failures}")
        return results


if __name__ == "__main__":
    response = sys.argv[1] == "--response"
    build, lean, dump, entry, *models = sys.argv[2 if response else 1:]
    replay(build, lean, dump, entry, tuple(models), experiment=RESPONSES if response else RECURRENCE)

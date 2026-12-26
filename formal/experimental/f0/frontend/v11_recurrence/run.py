"""Experimental recurrence replay. No CLI result or ledger entry is produced."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cli"))
import check

MODULES = ("V11Recurrence", "V11RecurrenceCert", "V11RecurrenceQuote", "V11RecurrenceSearch")
OPTIONS = """set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Recurrence
"""


def modules(model: str, key: str, count: int) -> dict[str, str]:
    """Replay the same three checks for each slice of the safety certificate."""
    pos, idx = map(int, key.split("."))
    name = json.dumps(model, ensure_ascii=False)
    depth = 0
    while count > 32 * 2**depth and depth < check.DEPTH:
        depth += 1
    leaves = check.turns(depth)
    parents = [p for d in reversed(range(depth)) for p in check.turns(d)]
    data = f"""import V11RecurrenceQuote
{OPTIONS}
def graph : Surface.Graph := inputGraph% "graph.json"
def subject : ConfinedContext := confined% "graph.json" {name}
def rule : Rule := recurrence% "graph.json" {name} {pos} {idx}
def ways : Map Way := routes% "ways.json"
def place : Occurrence := ⟨{pos}, {idx}⟩
theorem source : BoundQ graph {name} subject.base.scope subject := ⟨kernel_rfl%, rfl⟩
theorem reading : readRule graph {name} subject place = some rule := kernel_rfl%
"""
    for p in leaves:
        data += f'def t{p} : Tree := subtree% "cert.json" "{p}"\n'
    for p in parents:
        data += f'def v{p} : V := treeroot% "cert.json" "{p}"\n'
        data += f"def t{p} : Tree := .node t{p}0 v{p} t{p}1\n"
    data += "theorem starts : startsC subject.context t = true := kernel_rfl%\n"
    result = {"Data": data}
    join = "".join(f"import Part{p}\n" for p in leaves) + OPTIONS
    predicates = {"safe": "goodC subject.context t", "good": "row subject rule", "fair": "route subject ways"}
    for p in leaves:
        part = "import Data\n" + OPTIONS
        for label, pred in predicates.items():
            part += f"theorem {label}{p} : t{p}.every ({pred}) = true := kernel_rfl%\n"
        result["Part" + p] = part
    for p in parents:
        for label, pred in predicates.items():
            join += (f"theorem {label}{p} : EachState ({pred}) t{p} := "
                     f"EachState.node {label}{p}0 (kernel_rfl% : {pred} v{p} = true) {label}{p}1\n")
    result["Proof"] = join + f"""theorem verified : Claim graph {name} subject.base.scope place :=
  checked (ways := ways) source reading ⟨rfl, rfl⟩ starts safe kernel_rfl% good fair
"""
    result["Audit"] = """import Proof
import V11Audit
#eval auditRoot `verified [`F0.V11.readQ, `F0.V11.Recurrence.readRule, `F0.V11.Recurrence.checked] "verified"
"""
    return result


def run(lean: Path, lib: Path, job: Path, model: str) -> str:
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
    log = compile_one("Propose", f"""import V11RecurrenceSearch
#eval F0.V11.Search.proposeRecurrence "graph.json" {name}
""")
    print(log.strip(), flush=True)
    keys = [s.split()[1] for s in log.splitlines() if s.startswith("candidate ")]
    if not keys:
        return log.strip().splitlines()[-1]
    count = len(json.loads((job / "cert.json").read_bytes())["states"])
    for key in keys:
        for module, source in modules(model, key, count).items():
            output = compile_one(module, source)
        print(output.strip(), flush=True)
        print(f"kernel checked {model} {key}, {count} states, {spent:.2f} CPU seconds", flush=True)
    return "checked"


def replay(build: str, lean_path: str, dump: str, entry: str, models: tuple[str, ...],
           controls: bool = False) -> dict[str, str]:
    lean = Path(lean_path).resolve()
    lib = Path(build).resolve() / "lib"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for module in MODULES:
            shutil.copyfile(HERE / (module + ".lean"), base / (module + ".lean"))
            try:
                check.compile_module(lean, lib, base, module)
            except check.Refusal:
                print((base / (module + ".log")).read_text()[:4096])
                raise
        graph = subprocess.check_output([dump, entry])
        if controls:
            (base / "graph.json").write_bytes(graph)
            shutil.copyfile(HERE / "V11RecurrenceControls.lean", base / "V11RecurrenceControls.lean")
            try:
                check.compile_module(lean, lib, base, "V11RecurrenceControls")
            except check.Refusal:
                print((base / "V11RecurrenceControls.log").read_text()[:4096])
                raise
        results = {}
        failures = []
        for index, model in enumerate(models):
            print(model, flush=True)
            job = base / str(index)
            job.mkdir()
            for module in MODULES:
                shutil.copyfile(base / (module + ".olean"), job / (module + ".olean"))
            (job / "graph.json").write_bytes(graph)
            try:
                results[model] = run(lean, lib, job, model)
            except (check.Refusal, subprocess.TimeoutExpired, MemoryError) as error:
                print(f"open {model}: {error}", flush=True)
                failures.append(model)
        if failures:
            raise SystemExit(f"failed to replay {failures}")
        return results


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    replay(build, lean, dump, entry, tuple(models))

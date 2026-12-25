"""Controls of the fair refinements and of the binders of a fairness: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches every model of cases.spock and procs.spock and the target of the corpus, and compares the result with
  MODELS. With SPOCK it compares the Rust engine as well, and has the kernel check the engine's own lassos. The
  outcome of the engine is observed evidence and never a verdict;
- compiles V11FairRefineTargets and V11FairRefineControls beside freshly exported graphs, and audits every theorem.
  The target has 393 states and takes some minutes;
- changes one place in a source, and proves what the changed model has then: no verdict, or another one. The old
  model is not what the changed source reads as;
- checks that the statement rests on no certificate and no search, and that this check notices one.
"""
import csv
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import HEADER, ROOT  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

# It takes the same arguments. `lean` compiles one module, and `audit` audits theorems of others.
TEMPORAL = runpy.run_path(str(HERE.parent / "temporal/run.py"))
lean, audit = TEMPORAL["lean"], TEMPORAL["audit"]

BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]
OWN = "controls/fair_refine"
PLACES = {"cases": OWN, "procs": OWN, "par_reach": "spock/specs"}
LIMIT = 2000

# What the search says of each model, and then the engine. A lasso is given by the instance that it breaks, the
# length of its trace and the place that it goes back to, which is the last one if it stutters.
HOLDS, SWAY = "3.0 holds", "3.0 refuted 0 by 2 back 0"
MODELS: dict[tuple[str, str], tuple[str, str]] = {
    ("par_reach", "mc"): ("11.0 holds", "ok"),
    ("procs", "every"): ("5.0 holds, 5.1 holds", "ok"), ("procs", "some_process"): ("5.0 holds, 5.1 holds", "ok"),
    ("procs", "one"): ("5.0 refuted 1 by 2 back 1, 5.1 refuted 0 by 2 back 1", "property 2 back 1"),
    # The engine refuses to check it.
    ("procs", "reduced"): ("5.0 reduced, 5.1 reduced", "error"),
} | {("cases", m): x for m, x in {
    "arrives": (HOLDS, "ok"), "named": (HOLDS, "ok"), "closing": (HOLDS, "ok"), "pairs": (HOLDS, "ok"),
    "bound": (HOLDS, "ok"), "nothing_model": (HOLDS, "ok"), "asked": (HOLDS, "ok"),
    "cycle": (SWAY, "property 2 back 0"), "strong_goal": (SWAY, "property 2 back 0"),
    "idle": ("2.0 refuted 0 by 1 back 0", "property 1 back 0"),
    "several": (f"3.1 plain, {SWAY}, 3.2 holds", "property 2 back 0"),
    "each": ("3.0 refuted 1 by 2 back 0", "property 2 back 0"),
    # The engine takes a clause without an instance as one that holds.
    "nothing_goal": ("3.0 vacant", "ok"),
    "faulty_goal": ("3.0 undefined", "error"), "faulty_domain": ("3.0 unsupported", "error"),
    "faulty_map": ("older gap", "error"), "endless": ("3.0 unsupported", "error"),
    # These stay open here, and the engine has a meaning for them.
    "viewed": ("3.0 unsupported", "ok"), "viewed_model": ("3.0 unfair", "ok"), "constrained": ("3.0 constrained", "ok"),
    "trapped": ("3.0 unclosed", "error"), "state_first": ("older state", "invariant"),
    "wrong_step": ("3.0 violation step 3", "step_property"), "wrong_start": ("3.0 violation start 1", "property"),
}.items()}

# Name, file, model, texts to replace (each in a file), and then what the search says of the changed model and
# what the engine does.
Edit = tuple[str, str, str]
Change = tuple[str, str, str, list[Edit], str, str]
ARRIVES = "    fairness = [weakly_fair(State::narrow), strongly_fair(State::finish)];\n    refines = " \
          "[target::rises via State::low];\n"
CYCLE = "model cycle {\n    ..arrives;\n    fairness = [weakly_fair(State::narrow)];\n"
RISES = "spec rises {\n    init = State::zero;\n    next = State::up;\n    fairness = [weakly_fair(State::up)];\n"
EACH = "    fairness = [all z in {1, 2} { strongly_fair("
MISRA = "            weakly_fair(fn(s: State) { s.process(p) })\n"
MISRA_ALL = f"    fairness = [\n        all p: Proc {{\n{MISRA}        }},\n    ];\n"


def within(file: str, whole: str, old: str, new: str) -> list[Edit]:
    """A change of one place, which `whole` tells from others like it."""
    if whole.count(old) != 1:
        raise SystemExit(f"{whole!r} has {whole.count(old)} of {old!r}")
    return [(file, whole, whole.replace(old, new))]


SOURCES: list[Change] = [
    ("the target loses its fairness", "par_reach", "mc", [("par_reach", MISRA_ALL, "")],
     "10.0 refuted 0 by 1 back 0", "property 1 back 0"),
    ("the target is fair to one action of each process", "par_reach", "mc",
     within("par_reach", MISRA, "s.process(p)", "s.b(p)"), "11.0 refuted 0 by 1 back 0", "property 1 back 0"),
    ("the second process loses its clause", "procs", "every",
     [("procs", "    fairness = [all p: Proc {", "    fairness = [all p in CHOSEN {")],
     "5.0 refuted 1 by 2 back 1, 5.1 refuted 0 by 2 back 1", "property 2 back 1"),
    ("the strong clause becomes weak", "cases", "arrives", within("cases", ARRIVES, "strongly", "weakly"), SWAY,
     "property 2 back 0"),
    ("the strong clause is dropped", "cases", "arrives",
     within("cases", ARRIVES, ", strongly_fair(State::finish)", ""), SWAY, "property 2 back 0"),
    ("the cycle gets the strong clause", "cases", "cycle",
     within("cases", CYCLE, "(State::narrow)]", "(State::narrow), strongly_fair(State::finish)]"), HOLDS, "ok"),
    ("the map is constant", "cases", "arrives", within("cases", "y: if self.x == 2 { 1 } else { 0 }", "{ 1 }", "{ 0 }"),
     "3.0 refuted 0 by 3 back 2", "property 3 back 2"),
    ("the map is another function", "cases", "arrives", within("cases", ARRIVES, "State::low", "State::same"),
     "3.0 violation step 3", "step_property"),
    ("the spec asks for a strong clause", "cases", "cycle", within("target", RISES, "weakly", "strongly"), SWAY,
     "property 2 back 0"),
    ("the spec loses its fairness", "cases", "cycle",
     within("target", RISES, "    fairness = [weakly_fair(State::up)];\n", ""), "3.0 plain", "ok"),
    ("the clause is about another action", "cases", "cycle",
     within("target", RISES, "weakly_fair(State::up)", "weakly_fair(State::leave)"),
     "3.0 refuted 0 by 3 back 2", "property 3 back 2"),
    ("a value is left out", "cases", "each", within("target", EACH, "{1, 2}", "{1}"), HOLDS, "ok"),
    ("the values change", "cases", "each", within("target", EACH, "{1, 2}", "{2, 3}"), "3.0 refuted 0 by 2 back 0",
     "property 2 back 0"),
    ("no value is left", "cases", "each", within("target", EACH, "{1, 2}", "1..1"), "3.0 vacant", "ok"),
    ("a value is not used", "cases", "each", within("target", EACH + "fn(s: State) { s.to(z) })", "s.to(z)", "s.to(1)"),
     HOLDS, "ok"),
    ("the closure hides the binder", "cases", "arrives",
     within("cases", ARRIVES, "strongly_fair(State::finish)",
            "all z in {2} { strongly_fair(fn(z: State) { z.finish() }) }"),
     HOLDS, "ok"),
    ("a named fairness reads a binder around it", "cases", "arrives",
     [*within("cases", ARRIVES, "strongly_fair(State::finish)", "all z in {2} { State::hidden }"),
      ("cases", "    fn small(self)",
       "    fn hidden() -> Fairness { [strongly_fair(fn(s: State) { s.to(z) })] }\n    fn small(self)")],
     "refused modules: unresolved name z", "error"),
    ("a binder takes a pair apart", "cases", "arrives",
     within("cases", ARRIVES, "strongly_fair(State::finish)",
            "all (a, b) in {(1, 2)} { strongly_fair(fn(s: State) { s.to(b) }) }"), "3.0 unfair", "error"),
    ("a binder of some value", "cases", "arrives",
     within("cases", ARRIVES, "strongly_fair(State::finish)",
            "exists z in {2} { strongly_fair(fn(s: State) { s.to(z) }) }"), "3.0 unfair", "error"),
    ("the domain of the model faults", "cases", "arrives",
     within("cases", ARRIVES, "strongly_fair(State::finish)",
            "all z in 0..(1 / 0) { strongly_fair(fn(s: State) { s.to(z) }) }"), "3.0 unfair", "error"),
]


def folder(name: str) -> Path:
    return HERE if PLACES[name] == OWN else ROOT / PLACES[name]


def export(d: Path, name: str, out: str, edits: list[Edit] = []) -> None:
    """The graph of a source with the files it uses, some of them changed."""
    place = Path(PLACES[name])
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in folder(name).glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    for file, old, new in edits:
        target = d / "src" / place / f"{file}.spock"
        text = target.read_text()
        if text.count(old) != 1:
            raise SystemExit(f"{file}.spock has {text.count(old)} of {old!r}")
        target.write_text(text.replace(old, new))
    (d / out).write_bytes(subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=d / "src", check=True,
                                         capture_output=True, timeout=60).stdout)


def run_lean(d: Path, script: str, graph: str, model: str, cert: str) -> list[list[str]]:
    r = subprocess.run([LEAN, "-j1", "--run", OUT / script, graph, model, str(LIMIT), cert], cwd=d,
                       capture_output=True, text=True, timeout=600, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    return [x.split("\t") for x in (r.stdout + r.stderr).strip().splitlines()]


def search(d: Path, graph: str, model: str, cert: str) -> str:
    """What the search says of the model, as in MODELS."""
    said = []
    for kind, *rest in run_lean(d, "Run.lean", graph, model, cert):
        if kind == "request" and rest[1] != "selected":
            said.append(f"{rest[0]} {rest[1].split()[0]}")
        elif kind == "refuted":
            back = rest[3].removeprefix("back ") if rest[3] != "stutters" else str(int(rest[2]) - 1)
            said.append(f"{rest[0]} refuted {rest[1]} by {rest[2]} back {back}")
        elif kind == "violation":
            said.append(f"{rest[0]} violation {rest[1]} {rest[2]}")
        elif kind in ("holds", "unclosed", "undefined"):
            said.append(f"{rest[0]} {kind}")
        elif kind == "older":
            said.append(f"older {rest[0].split()[0]}")
        elif kind == "refused":
            said.append("refused " + rest[0].removeprefix("admission: "))
        elif kind not in ("request", "fairness", "no instance", "goal", "states"):
            raise SystemExit(f"the search says {kind} {rest} of {model}")
    return ", ".join(said) or "nothing asked"


def engine(d: Path, name: str, model: str) -> tuple[str, dict]:
    """The outcome of the Rust engine in the words of MODELS, and its report. A start that is none of the spec is a
    property without a loop."""
    r = subprocess.run([SPOCK, "check", f"{name}.spock", "--model", model, "--json", "--no-cache"],
                       cwd=d / "src" / PLACES[name], capture_output=True, text=True, timeout=600)
    found = [x for x in (json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")) if "outcome" in x]
    if len(found) != 1:
        return "no report", {}
    kind = found[0]["outcome"]["kind"]
    if kind == "property" and "back_to" in found[0]:
        kind += f" {len(found[0]['trace'])} back {found[0]['back_to']}"
    return kind, found[0]


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    for name in PLACES:
        export(d, name, f"{name}.json")
        listed = json.loads((d / f"{name}.json").read_text())["models"]
        if PLACES[name] == OWN and sorted(listed) != sorted(m for n, m in MODELS if n == name):
            raise SystemExit(f"MODELS and {name}.spock differ")
    replays = []

    def run(job: tuple[tuple[str, str], tuple[str, str]]) -> list[Row]:
        (name, model), (want, other) = job
        said = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [(f"{name}::{model}", "ok" if said == want else "FAILED", said)]
        if SPOCK:
            says, report = engine(d, name, model)
            rows.append((f"engine: {name}::{model}", "ok" if says == other else "FAILED", says))
            broken = re.search(r"([\d.]+) refuted (\d+)", want)
            if name == "cases" and broken and " back " in says:
                replays.append((model, *broken.groups(), [x["state"]["x"] for x in report["trace"]], report["back_to"]))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        rows = [row for rows in pool.map(run, MODELS.items()) for row in rows]
    # The property of this one has a proof of its own.
    said = [x[2] for x in run_lean(d, "RunTemporal.lean", "cases.json", "asked", "cases_asked.temporal.json")
            if x[0] == "property"]
    rows.append(("the property of cases::asked", "ok" if said == ["selected live"] else "FAILED", ", ".join(said)))
    (d / "replays.json").write_text(json.dumps(sorted(replays)))
    return rows


def replays() -> list[Row]:
    """The engine's own lassos of cases.spock, checked by the kernel. They need the compiled controls."""
    d = OUT / "models"
    text, names = "import V11FairRefineControls\nnamespace F0.V11.FairRefineControls\n", []
    for model, at, i, trace, back in json.loads((d / "replays.json").read_text()):
        context = re.sub(r"_(\w)", lambda x: x[1].upper(), model)
        ending = ".stutters" if back == len(trace) - 1 else f"(.back {back})"
        names.append(f"engine_{model}")
        text += (f"theorem engine_{model} : ∃ l, Loop.of ({trace}.map at') {ending} = some l ∧ Fails \"{model}\" "
                 f"{context} ⟨{at.replace('.', ', ')}⟩ {i} l :=\n"
                 f"  ⟨lasso {trace[:back]} {trace[back]} {trace[back + 1:]}, by decide +kernel, "
                 f"violationF {context}Bound kernel_rfl%⟩\n")
    code, out = lean(d, "Replays", text + "end F0.V11.FairRefineControls\n")
    if code or not names:
        return [("lassos of the engine", "FAILED", out[:300] or "none")]
    return audit(d, "ReplaysAudit", ["Replays"], {f"F0.V11.FairRefineControls.{n}": "" for n in names})


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem ([\w.]+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    return audit(d, f"{module}Audit", [module],
                 {f"{space}.{n}": "``F0.V11.readF" if n.endswith("Bound") else "" for n in names})


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module, path, space in (("V11FairRefine", LANE, "F0.V11"), ("V11FairRefineCert", LANE, "F0.V11"),
                                ("FairRefineStatementV11", LANE.parent / "statement_v11", "FairRefineStatementV11")):
        names = re.findall(r"^theorem ([\w.]+)", (path / f"{module}.lean").read_text(), re.M)
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11FairRefineQuote
import CanonicalQuote
{HEADER}
namespace F0.V11
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def reading(model: str) -> str:
    return f"""def context : FairContext := fair% "graph.json" "{model}"
theorem same : BoundF graph model context.program.scope context := ⟨kernel_rfl%, rfl⟩
"""


def proof(said: str) -> str:
    """What the kernel must accept of the changed model, for the first request that the search names."""
    if said.startswith("refused"):
        why = json.dumps(said.removeprefix("refused "))
        return ("theorem root : (∀ scope ks, ¬ SafeF graph model scope ks) ∧ (∀ scope k i l, "
                "¬ ViolationF graph model scope k i l) ∧ ∀ scope tr f, ¬ UnsafeF graph model scope tr f :=\n"
                f"  silentF (why := {why}) kernel_rfl%\n")
    at, kind, *rest = said.split(", ")[0].split()
    k = f"⟨{at.replace('.', ', ')}⟩"
    if kind == "holds":
        return f"""def states : Tree := tree% "cert.json"
theorem root : SafeF graph model context.program.scope [{k}] :=
  closedF (all := states) (p := fairProof% "cert.json" "{at}") same ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%
"""
    if kind == "refuted":
        return f"""theorem root :
    ViolationF graph model context.program.scope {k} {rest[0]} (fairLasso% "cert.json" "{at}") :=
  violationF same kernel_rfl%
"""
    if kind == "violation":
        return f"""theorem root : UnsafeF graph model context.program.scope (fairTrace% "cert.json") (.{rest[0]} {k}) :=
  unsafeF same kernel_rfl%
"""
    # It is not judged.
    return f"""theorem root : context.standings.map (·.1) = [{k}] ∧
    (∀ scope ks, {k} ∈ ks → ¬ SafeF graph model scope ks) ∧ ∀ scope i l, ¬ ViolationF graph model scope {k} i l :=
  ⟨kernel_rfl%, unjudgedF same.1 (by decide +kernel)⟩
"""


def changed(change: Change) -> list[Row]:
    name, file, model, edits, want, other = change
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", edits)
    said = search(d, "graph.json", model, "cert.json")
    rows = [(name, "ok" if said == want else "FAILED", said)]
    if SPOCK:
        says, _ = engine(d, file, model)
        rows.append((f"engine: {name}", "ok" if says == other else "FAILED", says))
    if said != want:
        return rows
    refused = said.startswith("refused")
    code, out = lean(d, "Control", data(model) + ("" if refused else reading(model)) + proof(said) + "end F0.V11\n")
    if code:
        return [*rows, (f"proof: {name}", "FAILED", out[:300])]
    rows += [(f"proof: {name}", *row[1:])
             for row in audit(d, "ControlAudit", ["Control"],
                         {"F0.V11.root": "" if refused else "``F0.V11.readF"})]
    if refused:
        return rows
    code, out = lean(d, "Old", f"""import Control
{HEADER}
namespace F0.V11
def old : FairContext := fair% "old.json" "{model}"
theorem root' : readF graph model = .ok old := kernel_rfl%
end F0.V11
""")
    rows.append((f"old model: {name}", "ok" if code and "(kernel)" in out else "FAILED",
                 "kernel type mismatch" if "(kernel)" in out else out[:200]))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = [*TEMPORAL["MEANING"], "V11FairRefine"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import FairRefineStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let names := (← getEnv).header.moduleNames
  let more := names.filter fun m => "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", out[:200] or "clean")]
    for module in ("V11FairRefineCert", "V11FairRefineQuote", "V11FairRefineSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED",
                     "noticed" if seen else out[:200]))
    code, out = lean(d, "Search", "import V11FairRefineSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(("audit: search import", "ok" if code and seen else "FAILED", "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    for script, entry in (("Run", "V11FairRefineSearch\ndef main := F0.V11.Search.mainF"),
                          ("RunTemporal", "V11TemporalSearch\ndef main := F0.V11.Search.mainT")):
        (OUT / f"{script}.lean").write_text(f"import {entry}\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        target = pool.submit(theorems, "V11FairRefineTargets", "F0.V11.FairRefineTargets")
        controls = pool.submit(theorems, "V11FairRefineControls", "F0.V11.FairRefineControls")
        others = [pool.submit(soundness), pool.submit(statement)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        rows += [row for f in [*sources, *others, controls, target] for row in f.result()]
    if SPOCK:
        rows += replays()
    with (OUT / "controls.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["control", "result", "observed"])
        writer.writerows(rows)
    for row in rows:
        print(*row, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()

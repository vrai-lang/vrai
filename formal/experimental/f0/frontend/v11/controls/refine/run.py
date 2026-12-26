"""Controls of the refinement maps: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches every model of low.spock and the targets of the corpus, and compares the result with MODELS. With
  SPOCK it compares the Rust engine as well. That is observed evidence and never a verdict;
- compiles V11RefineControls and V11RefineTargets beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves that the changed model has no verdict, or the other verdict it has
  then, and that the old model is not what the changed source reads as;
- checks that the statement rests on no certificate, and that this check notices one.
"""
import csv
import json
import os
import re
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

SPECS = ROOT / "spock/specs"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]

# What the search says of each model, and the engine if it says something else. The engine puts a request
# that fails on a step among the step properties, and one that fails at a start among the properties.
STEP, START, GAP = "step 3.0", "start 3.0", "gap"
MODELS: dict[str, tuple[str, str | None]] = {
    "capped": ("safe", None), "illegal": (STEP, None), "stutters": ("safe", None), "twice": ("safe", None),
    "twice_illegal": (STEP, None), "second": ("step 3.1", None), "first": (STEP, None), "renamed": ("safe", None),
    # The fair request is open here, and the engine finds that it fails.
    "one_fair": ("safe", "fairness"), "one_fair_illegal": ("step 3.1", None), "no_fairness": ("safe", None),
    "excluded_start": (START, None), "excluded_start_bad": ("hidden", "state"), "bad_start": (START, None),
    "excluded_step": (STEP, None), "excluded_step_by_step": (STEP, None), "unanswered": (GAP, None),
    "shared": (STEP, None), "undefined": (GAP, None), "undefined_outside": (GAP, None),
    "faulting_branch": (GAP, None), "faulting_outside": (GAP, None), "faulting_start": (GAP, None),
    "undefined_second": (GAP, None), "property_first": ("property", None), "property_holds": (STEP, None),
    "invariant_first": ("state", None), "early": (STEP, None), "early_start": (START, None),
    "early_property": ("property", None), "early_state": ("state", None), "early_outside": ("safe", None),
    "too_wide": ("safe", None), "too_many": (GAP, None),
    "unsupported": ("safe", None), "ranged": ("safe", None), "none": ("safe", None),
}
TARGETS = {("peterson", "two_procs"): "safe", ("increment_locked", "two_threads"): "safe",
           ("increment_racy", "two_threads"): "step 2.0"}

def instances(first: int, second: int, *, swapped: bool = False) -> list[tuple[str, str]]:
    """Each spec sees the constant of its own import and requires its own result type."""
    other = "as_first" if swapped else "as_second"
    return [
        ("use high;", f"""use high;
use bounded as alpha {{ const CAP = {first}; }}
use bounded as beta {{ const CAP = {second}; }}"""),
        ("impl State {", """impl State {
    fn as_first(self) -> alpha::Counter { alpha::Counter { x: self.x } }
    fn as_second(self) -> beta::Counter { beta::Counter { x: self.x } }"""),
        ("model twice {\n    ..capped;\n    refines = [high::count via State::capped, high::count via State::capped];",
         "model twice {\n    ..capped;\n    refines = [alpha::count via State::as_first, "
         f"beta::count via State::{other}];"),
    ]


# Name, file that has the model, model, file to change, text to replace, replacement, and then the reason that
# the reader gives, or the result that the search then has.
SOURCES = [
    ("two instances both allow four steps", "low", "twice", "low", instances(4, 5), "safe"),
    # The two constant bindings precede the four settings of the linked model.
    ("two instances only the first blocks", "low", "twice", "low", instances(3, 4), "step 5.0"),
    ("two instances only the second blocks", "low", "twice", "low", instances(4, 3), "step 5.1"),
    ("two instances cannot exchange maps", "low", "twice", "low", instances(4, 4, swapped=True),
     "refused map signature"),
    ("the two maps are swapped", "increment_locked", "two_threads", "increment_locked", [
        ("increment_abstract::main via State::as_abstract", "increment_abstract::main via State::as_racy"),
        ("increment_racy::main via State::as_racy", "increment_racy::main via State::as_abstract")],
     "refused map signature"),
    ("the two specs are swapped", "increment_locked", "two_threads", "increment_locked", [
        ("increment_abstract::main via", "increment_racy::main via"),
        ("increment_racy::main via State::as_racy", "increment_abstract::main via State::as_racy")],
     "refused map signature"),
    ("the map gives the model's own State", "low", "renamed", "low", [
        ("fn capped_too(self) -> high::State {\n        high::State {",
         "fn capped_too(self) -> State {\n        State {")], "refused map signature"),
    ("the map is an action", "low", "renamed", "low", [("via State::capped_too", "via State::up")],
     "refused map signature"),
    ("the map belongs to the spec's State", "low", "renamed", "low",
     [("via State::capped_too", "via high::State::up")], "refused map signature"),
    ("the map has a second parameter", "low", "renamed", "low",
     [("fn capped_too(self)", "fn capped_too(self, other: State)")], "refused method signature"),
    ("there are two maps of the name", "low", "renamed", "low",
     [("fn capped_too(self)", "fn capped(self)"), ("via State::capped_too", "via State::capped")],
     "refused modules: duplicate method"),
    ("the spec steps on another type", "low", "ranged", "high", [("next = Small::up", "next = State::up")],
     "refused action signature"),
    ("there is no such spec", "low", "capped", "low",
     [("refines = [high::count via State::capped];\n}\n\n// 4 is",
       "refines = [high::other via State::capped];\n}\n\n// 4 is")],
     "refused modules: unresolved name other"),
    ("the list is empty", "low", "stutters", "low",
     [("refines = [high::count via State::still];", "refines = [];")], "safe"),
    ("the setting is there twice", "low", "stutters", "low",
     [("refines = [high::count via State::still];", "refines = [high::count via State::still];" * 2)],
     "refused modules: duplicate model setting"),
    ("the body of a map changes", "peterson", "two_procs", "peterson", [("A4 => L2,", "A4 => L0,")], "step 3.0"),
    ("the body of a spec's action changes", "increment_locked", "two_threads", "increment_abstract",
     [("counter: self.counter + 1", "counter: self.counter + 2")], "step 2.0"),
    ("the start of a spec changes", "peterson", "two_procs", "lock",
     [("pc: { p -> L0 for p: Proc }, lock: 1", "pc: { p -> L0 for p: Proc }, lock: 0")], "start 3.0"),
    ("the second map becomes the one that fails", "increment_locked", "two_threads", "increment_locked",
     [("Done => increment_racy::Pc::Done", "Done => increment_racy::Pc::Start")], "step 2.1"),
]
# Changes that a request does not depend on, or that leave it open.
UNRELATED = [
    ("an invariant of the spec's own model is false", "peterson", "two_procs", "lock",
     [("==> self.lock == 0)", "==> self.lock == 7)")], "safe", "selected"),
    ("the spec becomes fair", "peterson", "two_procs", "lock",
     [("    next = State::next;\n}", "    next = State::next;\n    fairness = [weakly_fair(State::next)];\n}")],
     "safe", "fair"),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def source(name: str) -> Path:
    return HERE / f"{name}.spock" if name in ("low", "high") else SPECS / f"{name}.spock"


def export(d: Path, name: str, out: str, changed: str = "", edits: list[tuple[str, str]] = []) -> None:
    """The graph of a source with the files it uses, one of them changed."""
    place = Path("controls/refine" if name == "low" else "spock/specs")
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in HERE.glob("*.spock") if name == "low" else SPECS.glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    text = source(changed).read_text() if changed else ""
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{changed}.spock has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    if changed:
        (d / "src" / place / f"{changed}.spock").write_text(text)
    (d / out).write_bytes(subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=d / "src", check=True,
                                         capture_output=True, timeout=60).stdout)


def search(d: Path, graph: str, model: str, cert: str) -> tuple[str, list[str]]:
    """The result, as in MODELS, and the standing of each request."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "300", cert], cwd=d,
                       capture_output=True, text=True, timeout=600,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = [x.split("\t") for x in (r.stdout + r.stderr).strip().splitlines()]
    kind, *rest = lines[-1]
    if kind in ("step", "start"):
        kind += " " + rest[1]
    elif kind == "refused":
        kind += " " + rest[0].removeprefix("admission: ")
    return kind, [x[2] for x in lines[:-1] if x[0] == "request"]


def engine(d: Path, name: str, model: str) -> str:
    """The outcome of the Rust engine in the words of MODELS, without the occurrence, which it does not have."""
    place = d / "src" / ("controls/refine" if name == "low" else "spock/specs")
    r = subprocess.run([SPOCK, "check", f"{name}.spock", "--model", model, "--json", "--no-cache"], cwd=place,
                       capture_output=True, text=True, timeout=600)
    found = [json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")]
    if len(found) != 1 or found[0].get("outcome", {}).get("kind") in (None, "error") and not found[0].get("trace"):
        return "refused"
    kind, what = found[0]["outcome"]["kind"], found[0]["outcome"].get("name", "")
    return {"ok": "safe", "error": "gap", "invariant": "state",
            "step_property": "step" if what.startswith("refines ") else "property",
            "property": "start" if what.endswith(": initial states") else "fairness"}.get(kind, kind)


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    export(d, "low", "low.json")
    listed = json.loads((d / "low.json").read_text())["models"]
    if sorted(listed) != sorted(MODELS):
        raise SystemExit(f"MODELS and low.spock differ: {set(listed) ^ set(MODELS)}")
    jobs = [("low", m, want, other) for m, (want, other) in MODELS.items()]
    for (name, model), want in TARGETS.items():
        export(d, name, f"{name}.json")
        jobs.append((name, model, want, None))

    def run(job: tuple[str, str, str, str | None]) -> list[Row]:
        name, model, want, other = job
        cert = f"{name}.cert.json" if name != "low" else f"low_{model}.cert.json"
        kind, _ = search(d, f"{name}.json", model, cert)
        rows = [(f"{name}::{model}", "ok" if kind == want else "FAILED", kind)]
        if SPOCK:
            says = engine(d, name, model)
            rows.append((f"engine: {name}::{model}", "ok" if says == (other or want.split()[0]) else "FAILED", says))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        return [row for rows in pool.map(run, jobs) for row in rows]


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: "``F0.V11.readR" if n.endswith("Bound") else "" for n in names}
    return audit(d, f"{module}Audit", [module], {f"{space}.{n}": needs[n] for n in names})


def audit(d: Path, name: str, modules: list[str], roots: dict[str, str]) -> list[Row]:
    text = "".join(f"import {m}\n" for m in [*modules, "V11Audit"])
    code, out = lean(d, name, text + "".join(
        f'#eval auditRoot ``{n} [{need}] "{n}"\n' for n, need in roots.items()))
    # Lean breaks a long line of the report.
    seen = set(re.findall(r"AUDIT ([\w.']+): axioms \[[^\]]*\], legacy 0/0, search 0/0", " ".join(out.split())))
    return [(f"audit: {n}", "ok" if code == 0 and n in seen else "FAILED", "audited" if n in seen else out[:200])
            for n in roots]


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module, path in (("V11Refine", LANE), ("V11RefineCert", LANE),
                         ("RefineStatementV11", LANE.parent / "statement_v11")):
        space = "RefineStatementV11" if module == "RefineStatementV11" else "F0.V11"
        names = re.findall(r"^theorem ([\w.]+)", (path / f"{module}.lean").read_text(), re.M)
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11RefineQuote
import V11Refuse
import CanonicalQuote
{HEADER}
namespace F0.V11
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


CONTEXT = """def context : RefineContext := refine% "graph.json" "{model}"
theorem same : BoundR graph model .finite context.steps.context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""


def changed(spec: tuple) -> list[Row]:
    name, file, model, target, edits, want, *standing = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", target, edits)
    kind, standings = search(d, "graph.json", model, "cert.json")
    good = kind.startswith(want) and (not standing or standings == standing)
    rows = [(name, "ok" if good else "FAILED", " ".join([kind, *standings]))]
    if SPOCK:
        says = engine(d, file, model)
        other = {"the spec becomes fair": "fairness"}
        fits = says == other.get(name, want.split()[0])
        rows.append((f"engine: {name}", "ok" if fits else "FAILED", says))
    if not good:
        return rows
    text = data(model)
    if want.startswith("refused"):
        why = want.removeprefix("refused ")
        text += f"theorem root : Silent graph model := silent_of_refused (why := {json.dumps(why)}) kernel_rfl%\n"
    elif want == "safe":
        text += CONTEXT.format(model=model) + """def states : Tree := tree% "cert.json"
theorem root : SafeR graph model .finite context.steps.context.base.scope :=
  closedR (all := states) same ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%)
"""
    else:
        how, at = want.split()
        failure = f".{how} ⟨{at.replace('.', ', ')}⟩"
        text += CONTEXT.format(model=model) + f"""theorem root : ViolationR graph model .finite
    context.steps.context.base.scope (trace% "cert.json") ({failure}) := violationR same kernel_rfl%
"""
    code, out = lean(d, "Control", text + "end F0.V11\n")
    needs = "" if want.startswith("refused") else "``F0.V11.readR"
    rows += [(f"proof: {name}", "FAILED", out[:300])] if code else audit(d, "ControlAudit", ["Control"],
                                                                      {"F0.V11.root": needs})
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    if not want.startswith("refused") and not standing:
        code, out = lean(d, "Old", data(model) + f"""def old : RefineContext := refine% "old.json" "{model}"
theorem root : readR graph model .finite = .ok old := kernel_rfl%
end F0.V11
""")
        rows.append((f"old model: {name}", "ok" if code and "(kernel)" in out else "FAILED", "kernel type mismatch"))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step",
           "V11Refine"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import RefineStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", out[:200] or "clean")]
    for module in ("V11StepCert", "V11RefineCert", "V11RefineSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED",
                     "noticed" if seen else out[:200]))
    code, out = lean(d, "Search", "import V11RefineSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(("audit: search import", "ok" if code and seen else "FAILED", "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11RefineSearch\ndef main := F0.V11.Search.mainR\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [pool.submit(theorems, "V11RefineControls", "F0.V11.RefineControls"),
                  pool.submit(theorems, "V11RefineTargets", "F0.V11.RefineTargets"),
                  pool.submit(soundness), pool.submit(statement)]
        sources = [pool.submit(changed, s) for s in SOURCES + UNRELATED]
        rows += [row for f in sources + proved for row in f.result()]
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

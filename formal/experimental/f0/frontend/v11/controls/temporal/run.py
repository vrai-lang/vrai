"""Controls of the temporal properties: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches every model of cases.spock and swap.spock and the targets of the corpus, and compares the result
  with MODELS. With SPOCK it compares the Rust engine as well, and has the kernel check the engine's own lassos.
  The outcome of the engine is observed evidence and never a verdict;
- compiles V11TemporalTargets and V11TemporalControls beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves what the changed model has then: no verdict, or another one. The old
  model is not what the changed source reads as;
- checks that the statement rests on no certificate, no search and no Lasso library, and that this check notices
  one. The library of `v11_temporal` is audited there, and no module of this lane imports it.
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
from build import closure  # noqa: E402
from prove import HEADER, ROOT  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]
PLACES = {"cases": "controls/temporal", "swap": "controls/temporal", "tide_ferry": "spock/examples",
          "consensus": "spock/specs"}

# What the search says of each model, and then the engine. A lasso is given by the length of its trace and the
# place that it goes back to, which is the last one if it stutters.
HOLDS, SWAY, ENDS = "3.0 holds", "2 back 0", "3 back 2"
MODELS: dict[tuple[str, str], tuple[str, str]] = {
    ("tide_ferry", "recurring_windows"): (HOLDS, "ok"),
    ("tide_ferry", "windows_missed"): (f"3.0 refuted {SWAY}", f"property {SWAY}"),
    ("consensus", "live"): ("5.0 holds", "ok"),
    ("swap", "whole"): ("4.0 holds", "ok"),
    # The engine refuses to check it.
    ("swap", "reduced"): ("4.0 reduced", "error"),
} | {("cases", m): x for m, x in {
    "arrives": (HOLDS, "ok"), "late": (f"3.0 refuted {SWAY}", f"property {SWAY}"),
    "idle": ("2.0 refuted 1 back 0", "property 1 back 0"),
    "subcycle": (f"3.0 refuted {SWAY}", f"property {SWAY}"), "leads": (HOLDS, "ok"),
    "leads_late": (f"3.0 refuted {SWAY}", f"property {SWAY}"), "leads_first": (HOLDS, "ok"),
    # The engine reports the first failure, and checks the invariants first.
    "twice": (f"3.0 holds, 3.1 refuted {SWAY}, 3.2 refuted {ENDS}", "invariant"),
    "other_name": (HOLDS, "ok"), "named_fairness": (HOLDS, "ok"), "stays": (HOLDS, "ok"),
    "trapped": ("3.0 unclosed", "error"),
    # The engine does not ask for a fair behavior if every part is an invariant.
    "trapped_invariant": ("3.0 unclosed", "ok"),
    "trapped_fails": ("3.0 refuted 1 back 0", "property 1 back 0"), "initial": (HOLDS, "ok"),
    # The engine shows the state or the path that is enough, without a fair behavior through it.
    "initial_fails": (f"3.0 refuted {ENDS}", "property"), "invariant_fails": (f"3.0 refuted {ENDS}", "invariant"),
    "stability": (HOLDS, "ok"), "recurs": (f"3.0 refuted {ENDS}", f"property {ENDS}"),
    "inline": ("3.0 holds, 3.1 holds", "ok"), "connected": (HOLDS, "ok"),
    "partly": (f"3.0 refuted {ENDS}", "invariant"), "faulty": ("3.0 undefined", "error"),
    "faulty_elsewhere": (HOLDS, "ok"), "faulty_fairness": ("3.0 undefined", "error"),
    # The engine finds that one of the open properties fails.
    "pending": ("3.0 unsupported, 3.1 unsupported, 3.2 unsupported, 3.3 holds", "step_property"),
    # A request for strong fairness cannot supply the hypothesis that would prove its neighbor.
    "asked_fairness": (f"3.1 unsupported, 3.0 refuted {SWAY}, 3.2 holds", f"property {SWAY}"),
    "missing_fairness": ("3.0 unsupported, 3.1 holds", f"property {SWAY}"),
    "pending_fairness": ("3.0 unfair", "ok"), "pending_view": ("3.0 unfair", "ok"),
    "constrained": ("3.0 constrained", "ok"), "step_constrained": ("3.0 constrained", "ok"),
    "invariant_first": ("older state", "invariant"), "step_first": ("older step", "step_property"),
    "refinement_first": ("older refinement", "step_property"), "refines": (HOLDS, "ok"),
    # The fair refinement is open here, and the engine finds that it fails.
    "refines_fair": (HOLDS, "property 3 back 2"), "unasked": ("nothing asked", "ok"),
}.items()}

# Name, file, model, texts to replace, and then what the search says of the changed model and what the engine does.
Change = tuple[str, str, str, list[tuple[str, str]], str, str]
WINDOWS = "    fairness = [weakly_fair(State::turn), weakly_fair(State::sail)];\n"
RECUR = "    fairness = [weakly_fair(State::turn), strongly_fair(State::sail)];\n"
ACROSS = "eventually(State::across)"
STUTTER = "3.0 refuted 1 back 0"
ARRIVES = "    fairness = [weakly_fair(State::narrow), strongly_fair(State::finish)];\n    properties = " \
          "[State::eventually_done];\n    deadlock = false;\n}\n\n// finish is disabled"
DONE = "fn eventually_done() -> Temporal { eventually(State::done) }"


def arrives(old: str, new: str) -> list[tuple[str, str]]:
    """A change of the model `arrives` alone, whose settings other models repeat."""
    if ARRIVES.count(old) != 1:
        raise SystemExit(f"arrives has {ARRIVES.count(old)} of {old!r}")
    return [(ARRIVES, ARRIVES.replace(old, new))]


def eventually_done(body: str) -> list[tuple[str, str]]:
    return [(DONE, DONE.replace("eventually(State::done)", body))]


SOURCES: list[Change] = [
    ("the weak clause for turn is removed", "tide_ferry", "windows_missed",
     [(WINDOWS, WINDOWS.replace("weakly_fair(State::turn), ", ""))], STUTTER, "property 1 back 0"),
    ("the weak clause for sail becomes strong", "tide_ferry", "windows_missed",
     [(WINDOWS, WINDOWS.replace("weakly_fair(State::sail)", "strongly_fair(State::sail)"))], HOLDS, "ok"),
    ("the strong clause becomes weak", "tide_ferry", "recurring_windows",
     [(RECUR, RECUR.replace("strongly", "weakly"))], f"3.0 refuted {SWAY}", f"property {SWAY}"),
    ("the strong clause is dropped", "tide_ferry", "recurring_windows",
     [(RECUR, RECUR.replace(", strongly_fair(State::sail)", ""))], f"3.0 refuted {SWAY}", f"property {SWAY}"),
    ("the clauses change places", "tide_ferry", "recurring_windows",
     [(RECUR, "    fairness = [strongly_fair(State::sail), weakly_fair(State::turn)];\n")], HOLDS, "ok"),
    ("the formula becomes always", "tide_ferry", "recurring_windows",
     [(ACROSS, "always(State::across)")], "3.0 refuted 3 back 2", "invariant"),
    ("the predicate becomes another one", "tide_ferry", "windows_missed",
     [(ACROSS, "eventually(fn(s: State) { s.phase == Open })")], HOLDS, "ok"),
    ("the action of a clause changes", "tide_ferry", "recurring_windows",
     [("        require self.phase == Open;\n", "        require self.phase == Closed;\n")], HOLDS, "ok"),
    ("consensus loses its fairness", "consensus", "live",
     [("    fairness = [weakly_fair(State::next)];\n", "")], "5.0 refuted 1 back 0", "property 1 back 0"),
    # A bare predicate is still invalid. A singleton or a repeated formula retains every position.
    ("a property is a predicate", "cases", "arrives", arrives("[State::eventually_done]", "[State::done]"),
     "refused invalid or unsupported: properties", "error"),
    ("a property is listed twice", "cases", "arrives",
     arrives("[State::eventually_done]", "[State::eventually_done, State::eventually_done]"),
     "3.0 holds, 3.1 holds", "ok"),
    ("one unbracketed property", "cases", "arrives",
     arrives("[State::eventually_done]", "State::always_small"), HOLDS, "ok"),
    ("the expectation names another property", "cases", "arrives",
     arrives("deadlock = false;", "deadlock = false; expect = property(State::always_small);"),
     "refused invalid or unsupported: expect", "error"),
    ("the list is empty", "cases", "arrives", arrives("[State::eventually_done]", "[]"), "nothing asked", "ok"),
    ("the setting is there twice", "cases", "arrives",
     arrives("    deadlock", "    properties = [State::eventually_done];\n    deadlock"),
     "refused modules: duplicate model setting", "error"),
    ("a formula of the past", "cases", "arrives", eventually_done("eventually(once(State::done))"),
     "refused modules: unresolved name once", "error"),
    ("a formula of branching time", "cases", "arrives", eventually_done("possibly(State::done)"),
     "refused modules: unresolved name possibly", "error"),
    ("a formula refers to itself", "cases", "arrives", eventually_done("State::eventually_done()"),
     "3.0 unsupported", "error"),
    ("a clause for a predicate", "cases", "arrives", arrives("strongly_fair(State::finish)",
                                                              "strongly_fair(State::done)"), "3.0 unfair", "error"),
    ("a clause for an action with an argument", "cases", "arrives",
     arrives("strongly_fair(State::finish)", "strongly_fair(State::to)"), "3.0 unfair", "error"),
    ("a clause for a closure", "cases", "arrives",
     arrives("strongly_fair(State::finish)", "strongly_fair(fn(s: State) { s.finish() })"), "3.0 unfair", "ok"),
    ("the source has its own eventually", "cases", "arrives",
     [("    fn eventually_done()", "    fn eventually(p: Bool) -> Bool { !p }\n    fn eventually_done()")], HOLDS, "ok"),
    ("a clause within a formula", "cases", "arrives",
     eventually_done("weakly_fair(State::finish) ==> eventually(State::done)"), "3.0 unsupported", "ok"),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def folder(name: str) -> Path:
    return HERE if PLACES[name] == "controls/temporal" else ROOT / PLACES[name]


def export(d: Path, name: str, out: str, edits: list[tuple[str, str]] = []) -> None:
    """The graph of a source with the files it uses, itself changed."""
    place = Path(PLACES[name])
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in folder(name).glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    target = d / "src" / place / f"{name}.spock"
    text = target.read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{name}.spock has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    target.write_text(text)
    (d / out).write_bytes(subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=d / "src", check=True,
                                         capture_output=True, timeout=60).stdout)


def search(d: Path, graph: str, model: str, cert: str) -> str:
    """What the search says of the model, as in MODELS."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "300", cert], cwd=d,
                       capture_output=True, text=True, timeout=600,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    said = []
    for kind, *rest in (x.split("\t") for x in (r.stdout + r.stderr).strip().splitlines()):
        if kind == "property" and not rest[1].startswith("selected"):
            said.append(f"{rest[0]} {rest[1].split()[0]}")
        elif kind == "refuted":
            back = rest[2].removeprefix("back ") if rest[2] != "stutters" else str(int(rest[1]) - 1)
            said.append(f"{rest[0]} refuted {rest[1]} back {back}")
        elif kind in ("holds", "unclosed", "undefined"):
            said.append(f"{rest[0]} {kind}")
        elif kind == "older":
            said.append(f"older {rest[0]}")
        elif kind == "refused":
            said.append("refused " + rest[0].removeprefix("admission: "))
        elif kind not in ("property", "fairness", "states"):
            raise SystemExit(f"the search says {kind} {rest} of {model}")
    return ", ".join(said) or "nothing asked"


def engine(d: Path, name: str, model: str) -> tuple[str, dict]:
    """The outcome of the Rust engine in the words of MODELS, and its report."""
    r = subprocess.run([SPOCK, "check", f"{name}.spock", "--model", model, "--json", "--no-cache"],
                       cwd=d / "src" / PLACES[name], capture_output=True, text=True, timeout=600)
    found = [json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")]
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
        if name in ("cases", "swap") and sorted(listed) != sorted(m for n, m in MODELS if n == name):
            raise SystemExit(f"MODELS and {name}.spock differ")
    replays = []

    def run(job: tuple[tuple[str, str], tuple[str, str]]) -> list[Row]:
        (name, model), (want, other) = job
        said = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [(f"{name}::{model}", "ok" if said == want else "FAILED", said)]
        if SPOCK:
            says, report = engine(d, name, model)
            rows.append((f"engine: {name}::{model}", "ok" if says == other else "FAILED", says))
            if name == "cases" and "refuted" in want and " back " in says:
                # Search reports unsupported occurrences before the verdicts.
                at = next(part.split()[0] for part in want.split(", ") if " refuted " in part)
                replays.append((model, at, [x["state"]["x"] for x in report["trace"]], report["back_to"]))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        rows = [row for rows in pool.map(run, MODELS.items()) for row in rows]
    (d / "replays.json").write_text(json.dumps(sorted(replays)))
    return rows


def replays() -> list[Row]:
    """The engine's own lassos of cases.spock, checked by the kernel. They need the compiled controls."""
    d = OUT / "models"
    text, names = "import V11TemporalControls\nnamespace F0.V11.TemporalControls\n", []
    for model, at, trace, back in json.loads((d / "replays.json").read_text()):
        context = re.sub(r"_(\w)", lambda x: x[1].upper(), model)
        ending = ".stutters" if back == len(trace) - 1 else f"(.back {back})"
        names.append(f"engine_{model}")
        text += (f"theorem engine_{model} : ∃ l, Loop.of ({trace}.map at') {ending} = some l ∧ Fails \"{model}\" "
                 f"{context} ⟨{at.replace('.', ', ')}⟩ l :=\n"
                 f"  ⟨lasso {trace[:back]} {trace[back]} {trace[back + 1:]}, by decide +kernel, "
                 f"violationT {context}Bound kernel_rfl%⟩\n")
    code, out = lean(d, "Replays", text + "end F0.V11.TemporalControls\n")
    if code:
        return [("lassos of the engine", "FAILED", out[:300])]
    return audit(d, "ReplaysAudit", ["Replays"], {f"F0.V11.TemporalControls.{n}": "" for n in names})


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem ([\w.]+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: "``F0.V11.readT" if n.endswith("Bound") else "" for n in names}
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
    for module, path, space in (("V11Temporal", LANE, "F0.V11"), ("V11TemporalCert", LANE, "F0.V11"),
                                ("V11TemporalSplit", LANE, "F0.V11"),
                                ("TemporalStatementV11", LANE.parent / "statement_v11", "TemporalStatementV11")):
        names = re.findall(r"^theorem ([\w.]+)", (path / f"{module}.lean").read_text(), re.M)
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11TemporalQuote
import CanonicalQuote
{HEADER}
namespace F0.V11
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(said: str) -> str:
    """What the kernel must accept of the changed model."""
    if said.startswith("refused"):
        why = json.dumps(said.removeprefix("refused "))
        return ("theorem root : (∀ scope ks, ¬ SafeT graph model scope ks) ∧ ∀ scope k l, "
                f"¬ ViolationT graph model scope k l := silentT (why := {why}) kernel_rfl%\n")
    text = """def context : TemporalContext := temporal% "graph.json" "{model}"
theorem same : BoundT graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""
    if said == "nothing asked":
        return text + "theorem root : BoundT graph model context.base.scope context ∧ context.standings = [] := " \
                      "⟨same, kernel_rfl%⟩\n"
    parts = said.split(", ")
    if all(part.endswith(" holds") for part in parts):
        # Read a separate proof for each occurrence, even if the formulas are identical.
        places = [part.split()[0] for part in parts]
        keys = ", ".join(f"⟨{at.replace('.', ', ')}⟩" for at in places)
        body = f"""closedT (all := states) (p := proof% "cert.json" "{places[-1]}") same ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%"""
        for at in reversed(places[:-1]):
            body = f"""holdsT (all := states) (p := proof% "cert.json" "{at}") same ({body})
    kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%"""
        return text + f"""def states : Tree := tree% "cert.json"
theorem root : SafeT graph model context.base.scope [{keys}] :=
  {body}
"""
    at, kind, *_ = said.split()
    k = f"⟨{at.replace('.', ', ')}⟩"
    if kind == "refuted":
        return text + f"""theorem root : ViolationT graph model context.base.scope {k} (lasso% "cert.json" "{at}") :=
  violationT same kernel_rfl%
"""
    return text + f"""theorem root : context.standings.map (·.1) = [{k}] ∧
    (∀ scope ks, {k} ∈ ks → ¬ SafeT graph model scope ks) ∧ ∀ scope l, ¬ ViolationT graph model scope {k} l :=
  ⟨kernel_rfl%, unjudged same.1 (by decide +kernel)⟩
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
    code, out = lean(d, "Control", data(model) + proof(said).replace("{model}", model) + "end F0.V11\n")
    if code:
        return [*rows, (f"proof: {name}", "FAILED", out[:300])]
    needs = "" if want.startswith("refused") else "``F0.V11.readT"
    rows += [(f"proof: {name}", *row[1:]) for row in audit(d, "ControlAudit", ["Control"], {"F0.V11.root": needs})]
    if not want.startswith("refused"):
        code, out = lean(d, "Old", data(model) + f"""def old : TemporalContext := temporal% "old.json" "{model}"
theorem root : readT graph model = .ok old := kernel_rfl%
end F0.V11
""")
        rows.append((f"old model: {name}", "ok" if code and "(kernel)" in out else "FAILED", "kernel type mismatch"))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Refine",
           "V11Temporal"]
# Nothing of this lane may reach these.
FOREIGN = ["Lasso", "InteropLasso", "InteropLentil", "Lentil", "Pipeline"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        foreign = ", ".join(f"`{m}" for m in FOREIGN)
        return lean(d, name, f"""import TemporalStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let names := (← getEnv).header.moduleNames
  let more := names.filter fun m => "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  let far := names.filter fun m => ([{foreign}] : List Name).any (·.isPrefixOf m)
  unless far.isEmpty do throwError "the statement rests on {{far}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", out[:200] or "clean")]
    for module in ("V11TemporalCert", "V11TemporalQuote", "V11TemporalSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED",
                     "noticed" if seen else out[:200]))
    code, out = lean(d, "Search", "import V11TemporalSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(("audit: search import", "ok" if code and seen else "FAILED", "noticed" if seen else out[:200]))
    # The build resolves only modules of the repository. So an import of a library shows in the text.
    lane = [LANE / f"{m}.lean" for m in closure(["V11TemporalTargets", "V11TemporalControls", "V11TemporalSearch"])
            if (LANE / f"{m}.lean").is_file()]
    lane.append(LANE.parent / "statement_v11/TemporalStatementV11.lean")
    bad = [f"{p.name}: {m}" for p in lane for m in re.findall(r"^import ([\w.]+)", p.read_text(), re.M)
           if m.split(".")[0] in FOREIGN]
    rows.append(("no module imports a Lasso library", "FAILED" if bad else "ok",
                 ", ".join(bad) or f"{len(lane)} modules"))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11TemporalSearch\ndef main := F0.V11.Search.mainT\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        controls = pool.submit(theorems, "V11TemporalControls", "F0.V11.TemporalControls")
        proved = [pool.submit(theorems, "V11TemporalTargets", "F0.V11.TemporalTargets"), pool.submit(soundness),
                  pool.submit(statement)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        rows += [row for f in [*sources, *proved, controls] for row in f.result()]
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

"""Controls of the one path for handlers, generic functions and refinements.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane ("just build"), and OUT must not exist yet. The run

- searches the models of mail.spock and plain.spock and the targets of the lanes that this one connects, and
  compares the result with MODELS. With SPOCK it compares the Rust engine as well. That is observed evidence and
  never a verdict. The engine has to be built with the feature spock_types/experimental-upstream;
- compiles V11ComposeControls and V11ComposeTargets beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves that the changed model has no verdict, or the verdict it has then, and
  that the old normal form is not that of the changed source;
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

BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]

# The directory of each source. A program of several files is exported from there.
PLACES = {name: "controls/compose" for name in ("mail", "plain")} | {
    name: "spock/examples/effects" for name in ("init_order", "two_counters", "keyed_log")} | {
    "generic_pipeline": "spock/examples"} | {name: "spock/specs" for name in ("increment_racy", "peterson")}

OUTSIDE, COUNTED = "tally:State::outside", "tally:State::counted"
# What the search says of each model, with places in the source: the number of states or the failure, and then what
# the scope lists. Then the engine's result if it is not the same.
MODELS: dict[tuple[str, str], tuple[str, str | None]] = {
    ("mail", "hg"): ("safe 17 -", None),
    ("mail", "hg_false"): ('state ["false",2] -', None),
    ("mail", "hr"): (f"safe 17 refines@4:{OUTSIDE}", None),
    ("mail", "hgr"): (f"safe 18 step_properties@5,refines@6:{OUTSIDE},refines@6:{COUNTED}", None),
    ("mail", "one_fails"): (
        f"step 4.1 refines@4:fair_{OUTSIDE},refines@4:silent:State::outside,refines@4:{COUNTED}", None),
    # The engine judges the fairness that the claim leaves open.
    ("mail", "one_open"): (f"safe 17 refines@4:{COUNTED},refines@4:fair_{OUTSIDE}", "fairness"),
    ("mail", "steps_false"): ("property false 1 step_properties@4", None),
    ("mail", "bounded"): (f"safe 5 step_properties@5,refines@6:{OUTSIDE}", None),
    ("mail", "excluded_edge"): ("property false 0 step_properties@5", None),
    ("mail", "asks_nothing"): ("safe 17 -", None),
    ("plain", "grows"): ("safe 4 step_properties@3,refines@4:climb:Pile::as_level", None),
    ("plain", "without"): ("safe 4 step_properties@3", None),
    ("plain", "other"): (
        "step 4.1 step_properties@3,refines@4:climb:Pile::as_level,refines@4:still:Pile::as_level", None),
    ("plain", "again"): ("safe 4 step_properties@3,refines@4:climb:Pile::as_level", None),
    ("init_order", "m"): ("safe 625 -", None),
    ("two_counters", "m"): ("safe 625 -", None),
    ("keyed_log", "mem"): ("safe 103 -", None),
    ("keyed_log", "tail"): ("safe 83 -", None),
    ("generic_pipeline", "calibrated_batch"): ("safe 22 -", None),
    ("generic_pipeline", "unclipped_gain"): ('state ["false",0] expect@4', None),
    ("increment_racy", "two_threads"): (
        "step 2.0 refines@2:spock/specs/increment_abstract.spock#main:State::as_abstract", None),
    ("peterson", "two_procs"): ("safe 42 refines@3:spock/specs/lock.spock#main:State::as_lock", None),
}

MAP = "Tally { posted: self.sent, arrived: self.got.len() }"
FEW = "    fn few(self) -> Bool { "
LAST = "let last = next.sent;"
FIRST = "fn(x) { x == 0 }) + count"
LOCAL = "let g = self.sent;"
ADDED = "fn(x) { x + g }).len() <= g"
TAKE = "let (n, to) = self.net.recv();"
PUSH = "got: self.got.push(to), net: n }"
SOME = "[fair_tally via State::outside, silent via State::outside, tally via State::counted]"
SECOND = "reads a handler, a state or an action"

# Name, source, model, the texts to replace, and the result of the search without its scope. Then the engine's if
# it is not the same.
Change = tuple[str, str, str, list[tuple[str, str]], str, str | None]
SOURCES: list[Change] = [
    # maps
    ("the map forgets what was posted", "mail", "hr", [(MAP, MAP.replace("self.sent", "0"))], "step 4.0", None),
    ("the map starts at one post", "mail", "hr", [(MAP, MAP.replace("self.sent", "self.sent + 1"))], "start 4.0",
     None),
    ("the map swaps its fields", "mail", "hr",
     [(MAP, "Tally { posted: self.got.len(), arrived: self.sent }")], "step 4.0", None),
    ("the callback of the map counts double", "mail", "hgr",
     [("fn(x) { x >= 0 })", "fn(x) { x == 0 }) * 2")], "step 6.1", None),
    ("the callback of the map counts fewer", "mail", "hgr",
     [("fn(x) { x >= 0 })", "fn(x) { x == 0 })")], "safe 18", None),
    ("the map compares a handler", "mail", "hr",
     [(MAP, MAP.replace("self.got.len()", "if self.net == self.net { self.got.len() } else { 0 }"))],
     f"refused handlers: outside {SECOND}", "safe 17"),
    ("the map gives the state", "mail", "hr",
     [("fn outside(self) -> Tally { " + MAP + " }", "fn outside(self) -> State { self }")],
     f"refused handlers: outside {SECOND}", None),
    ("a spec has steps with effects", "mail", "hr",
     [("spec silent {\n    init = Tally::zero;\n    next = Tally::post;",
       "spec silent {\n    init = State::init;\n    next = State::next;")],
     "refused handlers: spec silent names a handler, an effect or the state", "safe 17"),
    # callbacks
    ("a callback captures the state", "mail", "hg",
     [(FIRST, FIRST.replace("x == 0", "x == 0 && self.sent >= 0"))],
     f"refused handlers: sorted_out {SECOND}", None),
    ("a callback captures the second state", "mail", "hgr", [("last > 0", "next.sent > 0")],
     f"refused handlers: counts {SECOND}", None),
    ("a callback captures a handler", "mail", "hg",
     [(LOCAL, LOCAL + "\n        let h = self.net;"), (FIRST, FIRST.replace("x == 0", "x == 0 && h == h"))],
     f"refused handlers: sorted_out {SECOND}", None),
    ("a callback asks more of what it captures", "mail", "hgr", [("last > 0", "last > 2")], "property false 1", None),
    ("a callback captures a value of the first state", "mail", "hgr",
     [(LAST, "let last = self.sent;")], "safe 18", None),
    ("the bound on what a callback captures is strict", "mail", "hg",
     [("fn(x) { x + g }).len() <= g", "fn(x) { x + g }).len() < g")], 'state ["false",2]', None),
    ("a closure stays in a local", "mail", "hg", [(LOCAL, LOCAL + "\n        let f = fn(x: Int) { x };")],
     "safe 17", None),
    ("a closure escapes into a sequence", "mail", "hg", [(ADDED, ADDED + " && [fn(x: Int) { x }].len() == 1")],
     "refused generics: sorted_out: a closure escapes", "safe 17"),
    ("a sequence of handlers", "mail", "hg",
     [("count(self.got, " + FIRST, "count([self.net], fn(x) { true }) - 1 + count(self.got, " + FIRST)],
     f"refused handlers: sorted_out {SECOND}", None),
    # receivers and pairs
    ("the receiver is stale", "mail", "hgr", [(TAKE, TAKE.replace("(n, to)", "(m, too)") + "\n        " + TAKE)],
     "refused handlers: take: the instance of net is used twice", None),
    ("the old instance goes back", "mail", "hgr", [(PUSH, PUSH.replace("net: n", "net: self.net"))],
     "refused handlers: take: net keeps a stale instance", None),
    ("no instance goes back", "mail", "hgr", [(PUSH, PUSH.replace(", net: n", ""))],
     "refused handlers: take: net keeps a stale instance", None),
    ("the names of a pair are swapped", "mail", "hgr",
     [("let (n, r) = self.net.send(to);", "let (r, n) = self.net.send(to);")],
     "refused handlers: post: n holds no instance", None),
    ("the handler gives its pair in the other order", "mail", "hr",
     [("(Slot { full: false, to: 0 }, self.to)", "(self.to, Slot { full: false, to: 0 })")],
     "unread gap: type mismatch at 819", None),
    ("a guard follows the operation", "mail", "hr",
     [("State { ..self, " + PUSH, "require self.sent > 0;\n        State { ..self, " + PUSH)],
     "refused handlers: take: a guard after an operation", None),
    ("the second operation may block", "mail", "hr",
     [("let (n, r) = self.net.send(to);\n        let d = self.clock.tick();",
       "let d = self.clock.tick();\n        let (n, r) = self.net.recv();")], "uncommitted", None),
    ("an effect is not bound", "mail", "hgr",
     [("    type Clock = Wrap;\n    next = State::next;\n    type Net = Bag;",
       "    next = State::next;\n    type Net = Bag;")], "refused handlers: an effect is not bound", None),
    # places
    ("a binding comes after the requests", "mail", "one_fails",
     [("    type Clock = Wrap;\n    refines = " + SOME + ";", "    refines = " + SOME + ";\n    type Clock = Wrap;")],
     "step 3.1", None),
    ("a setting comes before the requests", "mail", "one_fails",
     [("    refines = " + SOME + ";\n    deadlock = false;", "    deadlock = false;\n    refines = " + SOME + ";")],
     "step 5.1", None),
    ("the requests are in another order", "mail", "one_fails",
     [(SOME, "[silent via State::outside, fair_tally via State::outside, tally via State::counted]")], "step 4.0",
     None),
    # lists of requests
    ("the list is not empty any more", "mail", "asks_nothing",
     [("refines = [];", "refines = [silent via State::outside];")], "step 4.0", None),
    ("two empty lists", "mail", "asks_nothing", [("refines = [];", "refines = [];\n    refines = [];")],
     "refused generics: duplicate model setting", None),
    ("a list after an empty one", "mail", "asks_nothing",
     [("refines = [];", "refines = [];\n    refines = [tally via State::outside];")],
     "refused generics: duplicate model setting", None),
    ("the inherited list is not replaced", "plain", "without",
     [("    refines = [];\n", ""), ("refines = [climb via Pile::as_level];\n    deadlock",
                                   "refines = [still via Pile::as_level];\n    deadlock")], "step 4.0", None),
    # the second state
    ("a step property compares handlers", "mail", "hgr",
     [("self.sent <= next.sent &&", "self.clock == next.clock &&")], f"refused handlers: grows {SECOND}", None),
    ("a step constraint reads a handler of the second state", "mail", "bounded",
     [("next.sent <= 1 }", "next.sent <= 1 && next.net.full }")], f"refused handlers: early {SECOND}", None),
    ("a step property has another name for the second state", "mail", "hgr",
     [(LAST, "let other = next;\n        let last = other.sent;")], f"refused handlers: counts {SECOND}", None),
    ("a step property passes the second state on", "mail", "hgr",
     [(LAST, "let last = if self.grows(next) { next.sent } else { 0 };")],
     f"refused handlers: counts {SECOND}", None),
    ("a function that no setting lists takes a second state", "mail", "hgr",
     [(FEW, "    fn other(self, o: State) -> Bool { self.sent == o.sent }\n" + FEW)],
     f"refused handlers: a parameter of other {SECOND}", "safe 18"),
    ("the second state has another name", "mail", "hgr",
     [("fn grows(self, next: State) -> Bool { self.sent <= next.sent && self.got.len() <= next.got.len() }",
       "fn grows(self, later: State) -> Bool { self.sent <= later.sent && self.got.len() <= later.got.len() }")],
     "safe 18", None),
    ("a step property is false", "mail", "hgr", [("self.sent <= next.sent &&", "self.sent < next.sent &&")],
     "property false 0", None),
    ("the step constraint excludes less", "mail", "excluded_edge", [("next.sent <= 1 }", "next.sent <= 2 }")],
     "safe 17", None),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def export(d: Path, name: str, out: str, edits: list[tuple[str, str]] = []) -> None:
    """The graph of a source, with some places changed."""
    place = Path(PLACES[name])
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in (HERE if name in ("mail", "plain") else ROOT / place).glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    path = d / "src" / place / f"{name}.spock"
    text = path.read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{name}.spock has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    path.write_text(text)
    r = subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=d / "src", capture_output=True, timeout=60)
    if r.returncode or "root" not in json.loads(r.stdout):
        raise SystemExit(f"{name}.spock is no source: {r.stdout[:200]!r}")
    (d / out).write_bytes(r.stdout)


def search(d: Path, graph: str, model: str, cert: str) -> str:
    """The line that the search prints, with spaces for tabs."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "700", cert], cwd=d,
                       capture_output=True, text=True, timeout=600,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[-1].replace("\t", " ") if lines else "nothing"


def engine(d: Path, name: str, model: str) -> str:
    """The outcome of the Rust engine: "safe N", "refused" before the search, "error" during it, or the failure."""
    r = subprocess.run([SPOCK, "check", f"{name}.spock", "--model", model, "--json", "--no-cache", "--max-distinct",
                        "3000"], cwd=d / "src" / PLACES[name], capture_output=True, text=True, timeout=600)
    found = [x for x in map(json.loads, (x for x in r.stdout.splitlines() if x.startswith("{"))) if "outcome" in x]
    if len(found) != 1:
        return "nothing"
    kind, what = found[0]["outcome"]["kind"], found[0]["outcome"].get("name", "")
    if kind == "ok":
        return f"safe {found[0]['distinct']}"
    if kind == "error":
        return "error" if found[0]["distinct"] else "refused"
    return {"invariant": "state", "step_property": "step" if what.startswith("refines ") else "property",
            "property": "start" if what.endswith(": initial states") else "fairness"}.get(kind, kind)


def words(result: str) -> str:
    """A result of the search in the words of "engine", which has no places."""
    kind, *rest = result.split(" ")
    if kind == "safe":
        return f"safe {rest[0]}"
    if kind == "state":
        return {"step": "error", "deadlock": "deadlock", "false": "state"}[json.loads(rest[0])[0]]
    return "refused" if kind in ("refused", "unread", "uncommitted") else kind


def row(name: str, good: bool, seen: str) -> Row:
    return name, "ok" if good else "FAILED", seen


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    for name in PLACES:
        export(d, name, f"{name}.json")
        listed = json.loads((d / f"{name}.json").read_text())["models"]
        if sorted(listed) != sorted(m for n, m in MODELS if n == name):
            raise SystemExit(f"MODELS and {name}.spock differ: {listed}")

    def run(job: tuple[tuple[str, str], tuple[str, str | None]]) -> list[Row]:
        (name, model), (want, other) = job
        seen = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [row(f"{name}::{model}", seen == want, seen)]
        if SPOCK:
            says = engine(d, name, model)
            rows.append(row(f"engine: {name}::{model}", says == (other or words(want)), says))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        return [r for rows in pool.map(run, MODELS.items()) for r in rows]


READERS = "``F0.V11.Compose.compose, ``F0.V11.readR"


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: READERS if re.search("(Bound|Safe|Fails|Claim)$", n) else "" for n in names}
    return audit(d, f"{module}Audit", [module], {f"{space}.{n}": needs[n] for n in names})


def audit(d: Path, name: str, modules: list[str], roots: dict[str, str]) -> list[Row]:
    text = "".join(f"import {m}\n" for m in [*modules, "V11Audit"])
    code, out = lean(d, name, text + "".join(
        f'#eval auditRoot ``{n} [{need}] "{n}"\n' for n, need in roots.items()))
    # Lean breaks a long line of the report.
    seen = set(re.findall(r"AUDIT ([\w.']+): axioms \[[^\]]*\], legacy 0/0, search 0/0", " ".join(out.split())))
    return [row(f"audit: {n}", code == 0 and n in seen, "audited" if n in seen else out[:200]) for n in roots]


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module, path, space in (("V11Compose", LANE, "F0.V11.Compose"), ("V11ComposeCert", LANE, "F0.V11.Compose"),
                                ("ComposeStatementV11", LANE.parent / "statement_v11", "ComposeStatementV11")):
        text = (path / f"{module}.lean").read_text()
        names = re.findall(r"^theorem ([\w.']+)", text, re.M)
        if len(names) != len(re.findall(r"\btheorem [\w.']+", text)) or not names:
            raise SystemExit(f"{module} has a theorem that the audit does not see")
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11ComposeQuote
import V11Refuse
import CanonicalQuote
{HEADER}
namespace F0.V11.ComposeControl
open F0.V11.Compose
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(kind: str, rest: list[str], model: str) -> str:
    """A proof of what the search says. The scope is what "compose" gives for that of the normal form."""
    if kind == "refused":
        why = json.dumps(" ".join(rest))
        return f"theorem root : SilentQ graph model := silentQ_of_refused (why := {why}) kernel_rfl%\n"
    text = f"""def normal : Normal := composed% "graph.json" "{model}"
theorem same : compose graph model = .ok normal := kernel_rfl%
"""
    if kind == "unread":
        return text + "theorem root : SilentQ graph model := silentQ_of_steps same kernel_rfl%\n"
    text += f"""def context : RefineContext := composedContext% "graph.json" "{model}"
"""
    if kind == "uncommitted":
        return text + """theorem reads : readC normal.graph model = .ok context.steps.context := kernel_rfl%
theorem root : SilentQ graph model := silentQ_of_uncommitted same reads kernel_rfl%
"""
    text += """def scope : F0.Canonical.Coverage := (normal.scope context.steps.context.base.scope).getD .full
theorem bound : BoundQ graph model .finite scope normal context :=
  ⟨same, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""
    if kind == "safe":
        return text + """def states : Tree := tree% "cert.json"
theorem root : SafeQ graph model .finite scope := safeQ (all := states) bound kernel_rfl%
"""
    if kind == "state":
        failure, by = '.state (failure% "cert.json")', "stateQ bound kernel_rfl%"
    elif kind == "property":
        failure, by = f".step (.stepProperty{rest[0].capitalize()} {rest[1]})", "stepQ bound kernel_rfl%"
    else:
        at = "⟨" + rest[0].replace(".", ", ") + "⟩"
        text += f"""/-- The request that has this place in the source, at its place in what is read. -/
def read : Occurrence := ((context.standings.map (·.1)).find? fun k => normal.request k == some {at}).getD ⟨0, 0⟩
"""
        failure, by = f".refinement (.{kind} {at})", f"refinementQ (k := .{kind} read) bound kernel_rfl% kernel_rfl%"
    return text + f"""theorem root : ViolationQ graph model .finite scope (trace% "cert.json") ({failure}) := {by}
"""


def changed(spec: Change) -> list[Row]:
    name, file, model, edits, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", edits)
    seen = search(d, "graph.json", model, "cert.json")
    kind, *rest = seen.split(" ")
    verdict = kind in ("safe", "state", "property", "step", "start")
    short = " ".join([kind, *rest[:-1]]) if verdict else seen
    rows = [row(name, short == want, seen)]
    if SPOCK:
        says = engine(d, file, model)
        rows.append(row(f"engine: {name}", says == (other or words(short)), says))
    if short != want:
        return rows
    code, out = lean(d, "Control", data(model) + proof(kind, rest, model) + "end F0.V11.ComposeControl\n")
    needs = READERS if verdict else "``F0.V11.Compose.compose"
    rows += ([(f"proof: {name}", "FAILED", out[:300])] if code
             else audit(d, "ControlAudit", ["Control"], {"F0.V11.ComposeControl.root": needs}))
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    if verdict:
        code, out = lean(d, "Old", data(model) + f"""def old : Normal := composed% "old.json" "{model}"
theorem root : compose graph model = .ok old := kernel_rfl%
end F0.V11.ComposeControl
""")
        rows.append(row(f"old normal form: {name}", bool(code) and "(kernel)" in out, "kernel type mismatch"
                        if "(kernel)" in out else out[:200]))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Refine",
           "V11Specialize", "V11SpecializeRead", "V11Handle", "V11HandleCommit", "V11HandleRead", "V11Compose",
           "V11LinkImports"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import ComposeStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [row("the statement rests on no proof checker", code == 0, out[:200] or "clean")]
    for module in ("V11ComposeCert", "V11ComposeQuote", "V11ComposeSearch", "V11LinkImportsDuty",
                   "V11LinkImportsCert", "V11LinkImportsQuote", "V11LinkImportsSearch", "V11ElabPredicate"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append(row(f"the statement with {module}", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Search", "import V11ComposeSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(row("audit: search import", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Axiom", "axiom extra : 1 = 2\ntheorem root : 1 = 2 := extra\n")
    code, out = lean(d, "AxiomAudit", 'import Axiom\nimport V11Audit\n#eval auditRoot ``root [] "Axiom"\n')
    seen = "unexpected axiom extra" in out
    rows.append(row("audit: another axiom", bool(code) and seen, "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11ComposeSearch\ndef main := F0.V11.Search.mainQ\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [pool.submit(theorems, "V11ComposeTargets", "F0.V11.ComposeTargets"),
                  pool.submit(theorems, "V11ComposeControls", "F0.V11.ComposeControls"),
                  pool.submit(soundness), pool.submit(statement)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        rows += [r for f in sources + proved for r in f.result()]
    with (OUT / "controls.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["control", "result", "observed"])
        writer.writerows(rows)
    for r in rows:
        print(*r, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()

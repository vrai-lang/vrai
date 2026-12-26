"""Controls of the properties and the fair requests under one fairness: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches every model of cases.spock, views.spock and round.spock and the targets of the corpus, and compares the
  result with MODELS. With SPOCK it compares the Rust engine as well, and has the kernel check the engine's own
  lassos. The outcome of the engine is observed evidence and never a verdict;
- compiles V11BehaviorTargets and V11BehaviorControls beside freshly exported graphs, and audits every theorem. The
  largest target has 393 states and takes some minutes;
- changes one place in a source, and proves what the changed model has then: another verdict, or none. The old model
  is not what the changed source reads as;
- checks that round.spock is the source of spock_engine/tests/probe.rs, that the statement rests on no certificate and
  no search, that no proof imports a search, and that these checks notice one.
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
from build import closure, locate  # noqa: E402
from prove import HEADER, ROOT  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

# It takes the same arguments. `lean` compiles one module, and `audit` audits theorems of others.
TEMPORAL = runpy.run_path(str(HERE.parent / "temporal/run.py"))
lean, audit = TEMPORAL["lean"], TEMPORAL["audit"]

BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]
OWN = "controls/behavior"
PROBE = "spock/crates/spock_engine/tests/probe.rs"
PLACES = {"cases": OWN, "views": OWN, "round": OWN, "prisoner": "spock/specs", "prisoners": "spock/specs",
          "consensus": "spock/specs", "par_reach": "spock/specs", "tide_ferry": "spock/examples"}
LIMIT = 2000

# What the search says of each model, and then the engine. A lasso of a property has the length of its trace and the
# place that it goes back to, which is the last one if it stutters. That of a request has the instance before them.
HOLDS, SWAY, REST = "3.0 holds", "3.0 refuted 2 back 0", "3.0 refuted 1 back 0"
LOOP, STAY = "property 2 back 0", "property 1 back 0"
MODELS: dict[tuple[str, str], tuple[str, str]] = {
    ("prisoner", "solo"): ("5.0 holds", "ok"), ("prisoner", "solo_light_unknown"): ("5.0 holds", "ok"),
    ("prisoner", "three"): ("5.0 holds", "ok"), ("prisoner", "three_light_unknown"): ("5.0 holds", "ok"),
    ("prisoners", "four"): ("6.0 holds", "ok"), ("consensus", "live"): ("5.0 holds", "ok"),
    ("tide_ferry", "windows_missed"): (SWAY, LOOP), ("tide_ferry", "recurring_windows"): (HOLDS, "ok"),
    ("par_reach", "mc"): ("11.0 holds", "ok"), ("round", "round"): ("4.0 refuted 0 by 2 back 0", LOOP),
} | {("cases", m): x for m, x in {
    "bound": (HOLDS, "ok"), "late": (SWAY, LOOP), "shadowed": (SWAY, LOOP), "both": ("3.0 holds, 5.0 holds", "ok"),
    "split": ("3.0 holds, 3.1 refuted 2 back 0, 5.0 refuted 0 by 2 back 0", LOOP),
    # The engine takes a clause without an instance as one that holds.
    "nothing_model": (f"no instance 2.2, {HOLDS}", "ok"), "nothing_left": (f"no instance 2.1, {SWAY}", LOOP),
    "nothing_goal": (f"5.0 vacant, {HOLDS}", "ok"),
    # The engine does not ask for a fair behavior if the property is an invariant.
    "trapped": ("3.0 unclosed", "ok"),
    "pairs": ("3.0 unfair", "error"), "faulty_domain": ("3.0 unfair", "error"),
    "constrained": ("3.0 constrained", "ok"), "wrong_step": ("5.0 violation step 3", "step_property"),
    "state_first": ("older state", "invariant"), "unasked": ("nothing asked", "ok"),
}.items()} | {("views", m): x for m, x in {
    "viewed": (HOLDS, "ok"), "viewed_first": (HOLDS, "ok"), "unviewed": (SWAY, LOOP), "hidden": (REST, STAY),
    "shown": (HOLDS, "ok"), "constant": (REST, STAY), "forged": ("3.0 unclosed", "error"), "each": (HOLDS, "ok"),
    "strays": (HOLDS, "ok"), "view_faults": ("3.0 undefined", "error"), "view_faults_aside": ("3.0 undefined", "error"),
    # The engine stops at the first result that changes the view, before the one where it faults.
    # The subsets of 55 elements are past its own limit too.
    "view_faults_after": ("3.0 undefined", "ok"), "view_gaps": ("3.0 undefined", "error"),
    "mapped": ("3.0 holds, 5.0 holds, 5.1 holds", "ok"),
    "mapped_late": ("3.0 refuted 2 back 0, 5.0 refuted 0 by 2 back 0, 5.1 holds", LOOP),
    "goal_faults": ("3.0 holds, 5.0 undefined", "error"), "goal_gaps": ("3.0 holds, 5.0 undefined", "error"),
    "view_named": ("3.0 unfair", "error"), "view_captures": ("3.0 unfair", "error"),
    "view_pair": ("3.0 unfair", "error"), "view_twice": ("3.0 unfair", "error"), "view_label": ("3.0 unfair", "error"),
}.items()}

# Name, file, model, texts to replace (each in a file), and then what the search says of the changed model and
# what the engine does.
Edit = tuple[str, str, str]
Change = tuple[str, str, str, list[Edit], str, str]
FAIR = """    fairness = [
        all p: Prisoner {
            weakly_fair(fn(s: State) { s.warden_action(p) })
        },
    ];
"""
THREE = f"""model three {{
    type Prisoner = {{alice, bob, eve}};
    const LIGHT_UNKNOWN = false;
    init = State::init;
    next = State::next;
    invariants = [State::victory_ok];
    properties = [State::terminating];
{FAIR}"""
SOLO = THREE.replace("three", "solo_light_unknown").replace("{alice, bob, eve}", "{alice}").replace("false", "true")
BOUND = "    fairness = [weakly_fair(State::narrow), all z in {0, 2} { strongly_fair(fn(s: State) { s.to(z) }) }];\n" \
        "    properties = [State::eventually_done];\n"
VIEWED = "    fairness = [weakly_fair(State::next, changes: fn(s: State) { s.n })];\n    properties"
MAPPED = "    fairness = [weakly_fair(State::tick)];\n"
COUNTS = "    fairness = [weakly_fair(State::count, changes: fn(t: State) { t.y })];\n"


def within(file: str, whole: str, old: str, new: str) -> list[Edit]:
    """A change of one place, which `whole` tells from others like it."""
    if whole.count(old) != 1:
        raise SystemExit(f"{whole!r} has {whole.count(old)} of {old!r}")
    return [(file, whole, whole.replace(old, new))]


def view(body: str) -> list[Edit]:
    return within("views", VIEWED, "fn(s: State) { s.n }", body)


SOURCES: list[Change] = [
    ("the counter is never asked for", "prisoner", "three",
     within("prisoner", THREE, "all p: Prisoner", "all p in NORMAL_PRISONERS"),
     "5.0 refuted 3 back 2", "property 3 back 2"),
    ("the binder is shadowed", "prisoner", "three",
     within("prisoner", THREE, "            weakly_fair(fn(s: State) { s.warden_action(p) })\n",
            "            all p in {DESIGNATED_COUNTER} { weakly_fair(fn(s: State) { s.warden_action(p) }) }\n"),
     "5.0 refuted 2 back 1", "property 2 back 1"),
    ("the prisoners do nothing", "prisoner", "three",
     [("prisoner", "any { self.counter_action(p), self.standard_action(p) }", "self.counter_action(p)")],
     "5.0 refuted 2 back 1", "property 2 back 1"),
    ("the property asks for one more", "prisoner", "three",
     [("prisoner", "eventually(fn(s: State) { s.announced })",
       "eventually(fn(s: State) { s.count > VICTORY_THRESHOLD })")], "5.0 refuted 5 back 4", "property 5 back 4"),
    ("the model loses its fairness", "prisoner", "three", within("prisoner", THREE, FAIR, ""),
     "5.0 refuted 1 back 0", STAY),
    ("the model is reduced", "prisoner", "three",
     within("prisoner", THREE, FAIR, f"{FAIR}    symmetry = [Prisoner];\n"), "5.0 reduced", "error"),
    ("the binder is a pattern", "prisoner", "solo_light_unknown",
     within("prisoner", SOLO, "all p: Prisoner", "all (p, q) in {(DESIGNATED_COUNTER, 1)}"), "5.0 unfair", "error"),
    ("the counter loses its clause", "prisoners", "four",
     [("prisoners", "        weakly_fair(State::counter_step),\n", "")], "6.0 refuted 2 back 0", LOOP),
    ("the counter takes no step", "prisoners", "four", [("prisoners", "            self.counter_step(),\n", "")],
     "6.0 unclosed", "error"),
    ("the clause of the others is about the counter", "prisoners", "four",
     [("prisoners", "weakly_fair(fn(s: State) { s.non_counter_step(i) })", "weakly_fair(State::counter_step)")],
     "6.0 refuted 2 back 0", LOOP),
    ("consensus loses its fairness", "consensus", "live",
     [("consensus", "    fairness = [weakly_fair(State::next)];\n", "")], "5.0 refuted 1 back 0", STAY),
    ("the value that is needed changes", "cases", "bound", within("cases", BOUND, "{0, 2}", "{0, 1}"), SWAY, LOOP),
    ("no value is left", "cases", "bound", within("cases", BOUND, "{0, 2}", "2..2"), f"no instance 2.1, {SWAY}", LOOP),
    ("the closure hides the binder", "cases", "bound",
     within("cases", BOUND, "fn(s: State) { s.to(z) }", "fn(z: State) { z.finish() }"), HOLDS, "ok"),
    ("the property is asked twice", "cases", "bound",
     within("cases", BOUND, "[State::eventually_done]", "[State::eventually_done, State::always_small]"),
     "3.0 holds, 3.1 holds", "ok"),
    ("the view is dropped", "views", "viewed", within("views", VIEWED, ", changes: fn(s: State) { s.n }", ""),
     SWAY, LOOP),
    ("the view is the bit", "views", "viewed", view("fn(s: State) { s.b }"), SWAY, LOOP),
    ("the view is the whole state", "views", "viewed", view("fn(s: State) { s }"), SWAY, LOOP),
    ("the view is a pair", "views", "viewed", view("fn(s: State) { (s.n, s.n) }"), HOLDS, "ok"),
    ("the view calls a function", "views", "viewed", view("fn(s: State) { s.number() }"), HOLDS, "ok"),
    # The pinned loader refuses a closure with a result type, and the engine ignores that type.
    ("the view states its type", "views", "viewed", view("fn(s: State) -> Int { s.n }"),
     "refused modules: unsupported expression", "ok"),
    ("the view states another type", "views", "viewed", view("fn(s: State) -> Bool { s.n }"),
     "refused modules: unsupported expression", "ok"),
    ("the view is a pipe closure", "views", "viewed", view("|s: State| s.n"),
     "refused modules: unsupported expression", "error"),
    ("the view is of another type", "views", "viewed", view("fn(n: Int) { n }"), "3.0 unfair", "error"),
    ("the view is an action", "views", "viewed", view("fn(s: State) { s.tick() }"), "3.0 unfair", "error"),
    ("the view of the spec is dropped", "views", "mapped",
     within("target", COUNTS, ", changes: fn(t: State) { t.y }", ""), "3.0 holds, 5.0 holds, 5.1 holds", "ok"),
    ("the fairness of the model that it extends is used", "views", "mapped", within("views", MAPPED, MAPPED, ""),
     "3.0 holds, 5.0 holds, 5.1 holds", "ok"),
    ("the model of the probe is fair to the tick", "round", "round",
     [("round", "fairness = [weakly_fair(State::flip)]", "fairness = [weakly_fair(State::tick)]")], "4.0 holds", "ok"),
    ("the view of the probe is the bit", "round", "round",
     [("round", "changes: fn(s: State) { s.n }", "changes: fn(s: State) { s.b }")], "4.0 refuted 0 by 2 back 0", LOOP),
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


def search(d: Path, graph: str, model: str, cert: str) -> tuple[str, set[str]]:
    """What the search says of the model, as in MODELS, and the places that are requests."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, str(LIMIT), cert], cwd=d,
                       capture_output=True, text=True, timeout=600, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    said, requests = [], set()
    for kind, *rest in (x.split("\t") for x in (r.stdout + r.stderr).strip().splitlines()):
        if kind == "request":
            requests.add(rest[0])
        if kind in ("property", "request"):
            if not rest[1].startswith("selected"):
                said.append(f"{rest[0]} {rest[1].split()[0]}")
        elif kind == "refuted":
            at, *clause, length, back = rest
            back = back.removeprefix("back ") if back != "stutters" else str(int(length) - 1)
            said.append(f"{at} refuted {''.join(f'{i} by ' for i in clause)}{length} back {back}")
        elif kind == "violation":
            said.append(f"{rest[0]} violation {rest[1]} {rest[2]}")
        elif kind == "no instance":
            said.append(f"no instance {rest[0]}")
        elif kind in ("holds", "unclosed", "undefined"):
            said.append(f"{rest[0]} {kind}")
        elif kind == "older":
            said.append(f"older {rest[0].split()[0]}")
        elif kind == "refused":
            said.append("refused " + rest[0].removeprefix("admission: "))
        elif kind not in ("fairness", "view", "goal", "goal view", "states"):
            raise SystemExit(f"the search says {kind} {rest} of {model}")
    return ", ".join(said) or "nothing asked", requests


def engine(d: Path, name: str, model: str) -> tuple[str, dict]:
    """The outcome of the Rust engine in the words of MODELS, and its report."""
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
        said, _ = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [(f"{name}::{model}", "ok" if said == want else "FAILED", said)]
        if SPOCK:
            says, report = engine(d, name, model)
            rows.append((f"engine: {name}::{model}", "ok" if says == other else "FAILED", says))
            broken = re.search(r"([\d.]+) refuted (?:(\d+) by )?", want)
            if PLACES[name] == OWN and broken and " back " in says:
                trace = [x["state"] for x in report["trace"]]
                replays.append((name, model, *broken.groups(), trace, report["back_to"]))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        rows = [row for rows in pool.map(run, MODELS.items()) for row in rows]
    (d / "replays.json").write_text(json.dumps(sorted(replays, key=lambda x: x[:2])))
    return rows


def replays() -> list[Row]:
    """The engine's own lassos of the controls, checked by the kernel. They need the compiled controls."""
    d = OUT / "models"
    graphs = {"cases": ("subject", "three"), "views": ("views", "six"), "round": ("rounds", "six")}
    text, names = "import V11BehaviorControls\nnamespace F0.V11.BehaviorControls\n", []

    def state(s: dict[str, int | bool]) -> str:
        return f"at' {s['x']}" if "x" in s else f"st {s['n']} {str(s['b']).lower()}"

    for name, model, at, clause, trace, back in json.loads((d / "replays.json").read_text()):
        context = re.sub(r"_(\w)", lambda x: x[1].upper(), model)
        graph, tree = graphs[name]
        states, k = [state(s) for s in trace], f"⟨{at.replace('.', ', ')}⟩"
        ending = ".stutters" if back == len(trace) - 1 else f"(.back {back})"
        sees = (f"(seesB (all := {tree}) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)")
        goal = (f"(goalSeesB (all := {tree}) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)")
        says, proof = ((f"ViolationB {graph} \"{model}\" {context}.program.scope {k} l",
                        f"violationB {context}Bound {sees} kernel_rfl%") if clause is None else
                       (f"BrokenB {graph} \"{model}\" {context}.program.scope {k} {clause} l",
                        f"brokenB {context}Bound {sees} {goal} kernel_rfl%"))
        names.append(f"engine_{name}_{model}")
        text += (f"theorem {names[-1]} : ∃ l, Loop.of [{', '.join(states)}] {ending} = some l ∧ {says} :=\n"
                 f"  ⟨⟨[{', '.join(states[:back])}], {states[back]}, [{', '.join(states[back + 1:])}]⟩, "
                 f"by decide +kernel, {proof}⟩\n")
    code, out = lean(d, "Replays", text + "end F0.V11.BehaviorControls\n")
    if code or not names:
        return [("lassos of the engine", "FAILED", out[:300] or "none")]
    return audit(d, "ReplaysAudit", ["Replays"], {f"F0.V11.BehaviorControls.{n}": "" for n in names})


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem ([\w.]+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    return audit(d, f"{module}Audit", [module],
                 {f"{space}.{n}": "``F0.V11.readB" if n.endswith("Bound") else "" for n in names})


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module, path, space in (("V11Behavior", LANE, "F0.V11"), ("V11BehaviorAgree", LANE, "F0.V11"),
                                ("V11BehaviorCert", LANE, "F0.V11"),
                                ("BehaviorStatementV11", LANE.parent / "statement_v11", "BehaviorStatementV11")):
        names = re.findall(r"^theorem ([\w.]+)", (path / f"{module}.lean").read_text(), re.M)
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11BehaviorQuote
import CanonicalQuote
{HEADER}
namespace F0.V11
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


READING = """def context : BehaviorContext := behavior% "graph.json" "{model}"
theorem same : BoundB graph model context.program.scope context := ⟨kernel_rfl%, rfl⟩
"""
STATES = """def states : Tree := tree% "cert.json"
theorem starts : context.program.starts.all states.has = true := kernel_rfl%
theorem body : Clean context.program states states := (kernel_rfl% : clean context.program states states = true)
"""
BASE = """(closedB same ⟨rfl, rfl⟩ starts body kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))"""


def proof(said: str, requests: set[str]) -> str:
    """What the kernel must accept of the changed model, for the first entry that the search judges or leaves open."""
    if said.startswith("refused"):
        why = json.dumps(said.removeprefix("refused "))
        return f"""theorem root : (∀ scope ps ks, ¬ SafeB graph model scope ps ks) ∧
    (∀ scope k l, ¬ ViolationB graph model scope k l) ∧ (∀ scope k i l, ¬ BrokenB graph model scope k i l) ∧
      ∀ scope tr f, ¬ UnsafeB graph model scope tr f :=
  silentB (why := {why}) kernel_rfl%
"""
    at, kind, *rest = [x for x in said.split(", ") if not x.startswith("no instance")][0].split()
    k, asks = f"⟨{at.replace('.', ', ')}⟩", at in requests
    if kind == "holds" and asks:
        return STATES + f"""theorem root : SafeB graph model context.program.scope [] [{k}] :=
  requestB (p := fairProof% "cert.json" "{at}") same {BASE}.1 {BASE}.2 starts body kernel_rfl%
"""
    if kind == "holds":
        return STATES + f"""theorem root : SafeB graph model context.program.scope [{k}] [] :=
  propertyB (p := proof% "cert.json" "{at}") same {BASE}.1 starts body kernel_rfl%
"""
    if kind == "refuted" and asks:
        return STATES + f"""theorem root :
    BrokenB graph model context.program.scope {k} {rest[0]} (fairLasso% "cert.json" "{at}") :=
  brokenB same (seesB starts body kernel_rfl%) (goalSeesB starts body kernel_rfl%) kernel_rfl%
"""
    if kind == "refuted":
        return STATES + f"""theorem root :
    ViolationB graph model context.program.scope {k} (lasso% "cert.json" "{at}") :=
  violationB same (seesB starts body kernel_rfl%) kernel_rfl%
"""
    if kind == "unclosed":
        return """theorem root {ps ks} (safe : SafeB graph model context.program.scope ps ks) : ps = [] ∧ ks = [] :=
  unclosedB (xs := paths% "cert.json") (v := stuckState% "cert.json") (p := stuckProof% "cert.json") same kernel_rfl%
    (mem_iff.mp kernel_rfl%) kernel_rfl% safe
"""
    # A property that is not judged earns no credit, and is listed.
    return f"""theorem root : context.asks.map (·.1) = [{k}] ∧
    (∀ scope ps ks, {k} ∈ ps → ¬ SafeB graph model scope ps ks) ∧ ∀ scope l, ¬ ViolationB graph model scope {k} l :=
  ⟨kernel_rfl%, (unjudgedB same.1).1 (by decide +kernel)⟩
"""


def changed(change: Change) -> list[Row]:
    name, file, model, edits, want, other = change
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", edits)
    said, requests = search(d, "graph.json", model, "cert.json")
    rows = [(name, "ok" if said == want else "FAILED", said)]
    if SPOCK:
        says, _ = engine(d, file, model)
        rows.append((f"engine: {name}", "ok" if says == other else "FAILED", says))
    if said != want:
        return rows
    refused = said.startswith("refused")
    text = data(model) + ("" if refused else READING.replace("{model}", model)) + proof(said, requests)
    code, out = lean(d, "Control", text + "end F0.V11\n")
    if code:
        return [*rows, (f"proof: {name}", "FAILED", out[:300])]
    rows += [(f"proof: {name}", *row[1:])
             for row in audit(d, "ControlAudit", ["Control"], {"F0.V11.root": "``F0.V11.readB"})]
    if refused:
        return rows
    code, out = lean(d, "Old", f"""import Control
{HEADER}
namespace F0.V11
def old : BehaviorContext := behavior% "old.json" "{model}"
theorem root' : readB graph model = .ok old := kernel_rfl%
end F0.V11
""")
    rows.append((f"old model: {name}", "ok" if code and "(kernel)" in out else "FAILED",
                 "kernel type mismatch" if "(kernel)" in out else out[:200]))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = [*TEMPORAL["MEANING"], "V11FairRefine", "V11Behavior"]
PROOFS = ["V11BehaviorTargets", "V11BehaviorControls"]
FILES = [*(LANE / f"V11Behavior{x}.lean" for x in ("", "Agree", "Cert", "Quote", "Search", "Targets", "Controls")),
         LANE.parent / "statement_v11/BehaviorStatementV11.lean"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import BehaviorStatementV11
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
    for module in ("V11BehaviorCert", "V11BehaviorQuote", "V11BehaviorSearch", "V11BehaviorAgree"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED",
                     "noticed" if seen else out[:200]))
    code, out = lean(d, "Search", "import V11BehaviorSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(("audit: search import", "ok" if code and seen else "FAILED", "noticed" if seen else out[:200]))
    # The audit does not name the search of this lane, so its imports are looked at here as well.
    for module in [*PROOFS, "V11BehaviorSearch"]:
        found = sorted(m for m in closure([module]) if m.endswith("Search"))
        want = module == "V11BehaviorSearch"
        rows.append((f"searches under {module}", "ok" if bool(found) == want else "FAILED", ", ".join(found) or "none"))
    words = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
    code = {p.name: re.sub(r"/-.*?-/|--[^\n]*", "", p.read_text(), flags=re.S) for p in FILES}
    bad = [f"{name}: {word}" for name, text in code.items() for word in words.findall(text)]
    rows.append(("no axiom and no shortcut in the sources", "FAILED" if bad else "ok",
                 ", ".join(bad) or f"{len(FILES)} files"))
    source = (ROOT / PROBE).read_text().split('const ROUND: &str = r#"\n')[1].split('"#;')[0]
    same = (HERE / "round.spock").read_text() == source
    rows.append(("round.spock is the source of the probe", "ok" if same else "FAILED", PROBE))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11BehaviorSearch\ndef main := F0.V11.Search.mainB\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        targets = pool.submit(theorems, "V11BehaviorTargets", "F0.V11.BehaviorTargets")
        controls = pool.submit(theorems, "V11BehaviorControls", "F0.V11.BehaviorControls")
        others = [pool.submit(soundness), pool.submit(statement)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        rows += [row for f in [*sources, *others, controls, targets] for row in f.result()]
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

"""Controls of sources with imports, shared handlers and split-file generic functions.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK [NARROW]]

BUILD is a build of this lane ("just build"), and OUT must not exist yet. The run

- searches the token ring, the files beside this one and two examples, and compares the result with MODELS. With SPOCK
  it compares the Rust engine as well. That is observed evidence and never a verdict. SPOCK has the feature
  spock_types/experimental-upstream, and NARROW only the three features for struct lets, action guards and predicate
  patterns. NARROW has to give the same results, but for generic functions, which it refuses;
- compiles V11LinkImportsTargets and V11LinkImportsControls beside freshly exported graphs, and audits every theorem;
- changes a source, and proves that the changed model has no verdict, or the verdict it has then, and that the old flat
  file is not that of the changed source;
- breaks the ring and the predicate, and proves that the facts about them do not hold any more.
"""
import csv
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402
# The helpers of the composed controls, which take the same arguments.
SPEC = importlib.util.spec_from_file_location("compose_controls", HERE.parent / "compose" / "run.py")
base = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(base)
from prove import HEADER, ROOT  # noqa: E402

LANE, BUILD, OUT, LEAN, DUMP, SPOCK = base.LANE, base.BUILD, base.OUT, base.LEAN, base.DUMP, base.SPOCK
NARROW = Path(sys.argv[6]).resolve() if len(sys.argv) > 6 else None
Row, row, lean, audit = base.Row, base.row, base.lean, base.audit

# The directory of each source. All files that it may import are there.
OWN = ("mailbox", "shared", "pipeline", "patterns", "meter")
PLACES = {name: "controls/imports" for name in OWN} | {
    "token_ring": "spock/examples/effects", "generic_pipeline": "spock/examples", "order_pipeline": "spock/examples"}
GENERIC = {"pipeline", "generic_pipeline"}

LIVE = "fairness@5,refines@6:ring_spec::main:State::as_spec"
# What the search says of each model, with places in the flat model, as in ../compose/run.py. Then the engine's result
# if it is not the same.
MODELS: dict[tuple[str, str], tuple[str, str | None]] = {
    ("token_ring", "bag"): ("safe 6 -", None),
    ("token_ring", "fifo"): ("safe 6 -", None),
    ("token_ring", "lossy"): ("safe 6 -", None),
    ("token_ring", "live"): (f"safe 6 {LIVE}", None),
    ("meter", "bounded"): ("safe 2 -", None),
    ("mailbox", "slot"): ("safe 17 -", None),
    ("mailbox", "bag"): ("safe 18 -", None),
    ("mailbox", "slot_loses"): ('state ["false",2] -', None),
    ("mailbox", "lost"): ("safe 3 -", None),
    ("shared", "both"): ("safe 4 -", None),
    ("shared", "skewed"): ("safe 12 -", None),
    ("shared", "fails"): ('state ["false",1] -', None),
    ("pipeline", "calibrated_batch"): ("safe 22 -", None),
    ("pipeline", "unclipped_gain"): ('state ["false",0] expect@4', None),
    ("pipeline", "units"): ("safe 22 -", None),
    ("pipeline", "captures"): ("safe 22 -", None),
    ("generic_pipeline", "calibrated_batch"): ("safe 22 -", None),
    ("generic_pipeline", "unclipped_gain"): ('state ["false",0] expect@4', None),
    ("order_pipeline", "validated_orders"): ("safe 44 -", None),
    ("order_pipeline", "unchecked_discount"): ('state ["false",0] expect@4', None),
    ("patterns", "guarded"): ("safe 7 properties@3", None),
    ("patterns", "falls"): ('state ["false",1] -', None),
}

RING, BOX, SHARED, PIPE, STAGES, PATTERNS = "token_ring", "mailbox", "shared", "pipeline", "stages", "patterns"
USE = "use ring_spec { const N = N; }"
LOST = "Sent::Lost => State { ..self, net },"
ARRIVES = "Msg::Token => State { ..self, has: self.has.update(to, true), net },"
MAP = "{n -> self.has[n] for n: Node} }"
FAIR = "    fairness = [weakly_fair(State::deliver)];\n"
BOTH = "State { ..self, up, down, a, b }"
SCALE = "fn scale(x: Int) -> Int { x + 100 }"
LAST = "&& above([0, 5, 9], g) == 2"
SECOND = "reads a handler, a state or an action"
WAIT = [(RING, "    action deliver(self) -> State {\n",
         "    action deliver(self) -> State {\n        require self.holders() == 1;\n"),
        (RING, "    refines = [ring_spec::main via State::as_spec];",
         "    refines = [ring_spec::main via State::as_spec];\n    deadlock = false;")]

# Name, source, model, the texts to replace with their files, and the result of the search without its scope. Then the
# engine's if it is not the same.
Edit = tuple[str, str, str]
Change = tuple[str, str, str, list[Edit], str, str | None]


def receipt(value: str, extra: str = "") -> list[Edit]:
    """Only the type of the model constant makes the imported constructor available."""
    return [
        (BOX, "const SIZE: Int;", "const SIZE: Int;\ntype Receipt = wire::Sent;\nconst RESULT: Receipt;\n" + extra),
        (BOX, "const SIZE = 2;", f"const SIZE = 2;\n    const RESULT = {value};"),
        (BOX, "fn few(self) -> Bool {", "fn few(self) -> Bool { RESULT == wire::Sent::Delivered &&"),
    ]


def int_method(op: str) -> list[Edit]:
    """The receiver is built in, but CAP belongs to the defining file."""
    return [
        ("wire", "const CAP: Int;", "const CAP: Int;\nimpl Int { fn fits(self) -> Bool { self " + op + " CAP } }"),
        (BOX, "fn few(self) -> Bool {", "fn few(self) -> Bool { self.posted.fits() &&"),
    ]


BARE_ARMS = [(BOX, "wire::Sent::Delivered =>", "Delivered =>"), (BOX, "wire::Sent::Full =>", "Full =>")]

SOURCES: list[Change] = [
    ("bare imported arms", BOX, "slot", BARE_ARMS, "safe 17", None),
    ("bare imported arms observe a lost send", BOX, "slot_loses", BARE_ARMS, 'state ["false",2]', None),
    ("bare imported arm belongs to another type", BOX, "slot",
     [("wire", "type Sent =", "type Other = | Absent;\ntype Sent ="),
      (BOX, "wire::Sent::Delivered =>", "Absent =>")],
     "unread gap: constructor of another type at 1409", "safe 17"),
    ("bare imported arm has two possible owners", BOX, "slot",
     [*BARE_ARMS, (BOX, "const SIZE: Int;", "const SIZE: Int;\ntype Other = | Delivered;")],
     "refused imports: ambiguous constructor Delivered", "safe 17"),
    ("imported effect wrapper", BOX, "slot", [
        ("wire", "struct Bag {", """struct Relay { slot: Slot }
impl Net for Relay {
    action new() -> Self { let slot = Slot::new(); Relay { slot } }
    action send(self, to: Id) -> (Self, Sent) {
        let (slot, result) = self.slot.send(to);
        (Relay { slot }, result)
    }
    action recv(self) -> (Self, Id) {
        let (slot, id) = self.slot.recv();
        (Relay { slot }, id)
    }
}
struct Bag {""")], "safe 17", None),
    ("imported Int method excludes the endpoint", "meter", "bounded",
     [("threshold", "self <= 5", "self < 5")], 'state ["false",0]', None),
    ("imported Int method reads its own constant", BOX, "slot", int_method("<="), "safe 17", None),
    ("imported Int method rejects a full mailbox", BOX, "slot", int_method("<"), 'state ["false",1]', None),
    ("imported Int method also defined locally", BOX, "slot", int_method("<=") + [
        (BOX, "const SIZE: Int;", "const SIZE: Int;\nimpl Int { fn fits(self) -> Bool { false } }")],
     "refused imports: a method is defined twice", "state"),
    # inherited bindings and substituted constants
    ("the declared type supplies the constructor", BOX, "slot", receipt("Delivered"), "safe 17", None),
    ("another constructor of the same type", BOX, "slot", receipt("Full"), 'state ["false",1]', None),
    ("a local constant shadows the constructor", BOX, "slot",
     receipt("Delivered", "const Delivered: Receipt = wire::Sent::Full;"), 'state ["false",1]', None),
    ("a constructor of an unrelated type", BOX, "slot",
     receipt("Absent") + [("wire", "type Sent =", "type Other = | Absent;\ntype Sent =")],
     "refused imports: constructor out of sight Absent", "refused"),
    ("fifo keeps the inherited handler", RING, "fifo", [(RING, "    ..bag;\n    type Net = Fifo;", "    ..bag;")],
     "safe 6", None),
    ("the import gives no N", RING, "lossy", [(RING, USE, "use ring_spec;")],
     "unread admission: modules: unbound constant", None),
    ("the import gives another N", RING, "live", [(RING, USE, USE.replace("= N", "= 2"))], "safe 6", "start"),
    ("the import gives a name that is not here", RING, "live", [(RING, USE, USE.replace("= N", "= M"))],
     "refused imports: unresolved name M", None),
    ("the ring has two nodes", RING, "live", [(RING, "const N = 3;", "const N = 2;")], "safe 4", None),
    ("bag keeps the inherited handler", BOX, "bag", [(BOX, "    type wire::Net = wire::Bag;\n", "")],
     'state ["false",3]', None),
    ("the import gives a smaller CAP", BOX, "slot", [(BOX, "const CAP = SIZE;", "const CAP = 1;")], "safe 7", None),
    # receivers and results
    ("the receiver of the delivery is stale", RING, "lossy", [(RING, ARRIVES, ARRIVES.replace(", net }", " }"))],
     "refused handlers: deliver: net keeps a stale instance", None),
    ("the pass gives the old network back", RING, "lossy", [(RING, LOST, LOST.replace("net }", "net: self.net }"))],
     "refused handlers: pass: net keeps a stale instance", None),
    ("the names of the nested pair are swapped", RING, "lossy",
     [(RING, "let (net, (to, m)) =", "let (net, (m, to)) =")],
     "unread gap: constructor pattern at 2667", None),
    ("a lost send drops the token", RING, "lossy",
     [(RING, LOST, LOST.replace("net }", "has: self.has.update(n, false), net }"))], 'state ["deadlock"]', None),
    ("a delivered send keeps the token", RING, "lossy",
     [(RING, "State { ..self, has: self.has.update(n, false), net },", "State { ..self, net },")],
     'state ["false",1]', None),
    ("a guard follows the operation", RING, "lossy",
     [(RING, "        match m {\n", "        require self.has[0];\n        match m {\n")],
     "refused handlers: deliver: a guard after an operation", None),
    # opacity
    ("the invariant reads the network", RING, "lossy",
     [(RING, "self.holders() <= 1", "self.holders() <= 1 && self.net == self.net")],
     f"refused handlers: at_most_one {SECOND}", "safe 6"),
    ("the map reads the network", RING, "live",
     [(RING, MAP, MAP.replace("self.has[n]", "self.has[n] && self.net == self.net"))],
     f"refused handlers: as_spec {SECOND}", "safe 6"),
    # the open request. The search leaves it open, and the engine judges it.
    ("the deliveries are not fair", RING, "live", [(RING, FAIR, "")], "safe 6", "fairness"),
    ("the map says that all hold the token", RING, "live", [(RING, MAP, MAP.replace("self.has[n]", "true"))], "safe 6",
     "start"),
    ("the delivery can wait for good", RING, "live", WAIT, "safe 2", "fairness"),
    # an effect of another file
    ("a handler of the other effect of that name", BOX, "bag",
     [(BOX, "type wire::Net = wire::Bag;", "type wire::Net = Slot;")], "refused handlers: a binding to no handler",
     None),
    ("a handler there for the effect here", BOX, "slot", [(BOX, "type Net = Slot;", "type Net = wire::Slot;")],
     "refused handlers: a binding to no handler", None),
    ("the place asks for the other effect", BOX, "slot", [(BOX, "out: any wire::Net", "out: any Net")],
     "refused handlers: init: out is no instance of Net", None),
    ("the start asks for the other effect", BOX, "slot",
     [(BOX, "let out = wire::Net::new();", "let out = Net::new();")],
     "refused handlers: init: out is no instance of wire::Net", None),
    ("the instances of the two effects change places", BOX, "slot",
     [(BOX, "posted: self.posted + 1, out, log }", "posted: self.posted + 1, out: log, log: out }")],
     "refused handlers: post: log is no instance of wire::Net", None),
    ("the unit of an imported type is missing", BOX, "slot",
     [(BOX, "action recv(self) -> (Lost, wire::Id)", "action recv(self) -> (Lost, Id)")],
     "refused imports: unresolved name Id", None),
    ("the handler there keeps the message", BOX, "slot",
     [("wire", "(Slot { full: false, to: 0 }, self.to)", "(self, self.to)")], 'state ["false",1]', None),
    ("the handler there says that it delivered", BOX, "slot_loses",
     [("wire", "(self, Sent::Full)", "(self, Sent::Delivered)")], "safe 17", None),
    # one struct for two effects
    ("another operation of the same effect", SHARED, "both",
     [(SHARED, "    action both(self) -> State {\n        let (up, a) = self.up.rise();",
       "    action both(self) -> State {\n        let (up, a) = self.up.stay();")], 'state ["false",0]', None),
    ("an operation of the other effect", SHARED, "both", [(SHARED, "self.down.fall()", "self.down.rise()")],
     "refused handlers: both: Down has no rise", None),
    ("the instance of the other effect", SHARED, "both", [(SHARED, "self.down.fall()", "self.up.fall()")],
     "refused handlers: both: the instance of up is used twice", None),
    ("one instance in both places", SHARED, "both", [(SHARED, BOTH, BOTH.replace("down,", "down: up,"))],
     "refused handlers: both: up holds no instance", None),
    ("the instances of one struct change places", SHARED, "both",
     [(SHARED, BOTH, BOTH.replace("up, down,", "up: down, down: up,"))],
     "refused handlers: both: down is no instance of Up", None),
    ("the two effects name an operation alike", SHARED, "both",
     [(SHARED, "action high() -> Self;\n    action fall(self)", "action high() -> Self;\n    action rise(self)"),
      (SHARED, "Cell { v: 3 } }\n    action fall(self)", "Cell { v: 3 } }\n    action rise(self)"),
      (SHARED, "self.down.fall()", "self.down.rise()")], "refused imports: a method is defined twice", None),
    ("the second effect starts like the first", SHARED, "both",
     [(SHARED, "action high() -> Cell { Cell { v: 3 } }", "action high() -> Cell { Cell { v: 0 } }")],
     'state ["false",0]', None),
    ("one effect is not bound", SHARED, "both",
     [(SHARED, "model both { type Up = Cell; type Down = Cell;", "model both { type Up = Cell;")],
     "refused handlers: an effect is not bound", None),
    # generic functions of another file
    ("the function here in the place of the one there", PIPE, "units",
     [(PIPE, "stages::map_seq([1, g], stages::scale)", "stages::map_seq([1, g], scale)")], 'state ["false",0]', None),
    ("the generic function there in the place of the one here", PIPE, "units",
     [(PIPE, "&& count([1, 2, g]", "&& stages::count([1, 2, g]")], 'state ["false",0]', None),
    ("the function there is another", PIPE, "units", [(STAGES, "x + 100", "x + 99")], 'state ["false",0]', None),
    ("the clamp there lets one more through", PIPE, "calibrated_batch",
     [(STAGES, "{ limit } else if", "{ limit + 1 } else if")], 'state ["false",0]', None),
    ("the callback holds another local", PIPE, "captures", [(PIPE, "fn(x) { x == n }", "fn(x) { x == g }")],
     'state ["false",0]', None),
    ("a function that is nowhere", PIPE, "units", [(PIPE, "stages::shifted([g])", "stages::moved([g])")],
     "refused imports: unresolved name moved", None),
    ("an imported name that is here too", PIPE, "units", [(PIPE, "use stages;", "use stages;\nuse stages::{count};")],
     "refused imports: ambiguous import", "state"),
    ("a closure stays in a local", PIPE, "captures",
     [(PIPE, "let xs = [n, 0];", "let xs = [n, 0];\n        let f = fn(x: Int) { x };")],
     "safe 22", None),
    ("a closure escapes into a sequence", PIPE, "captures",
     [(PIPE, LAST, LAST + " && [fn(x: Int) { x }].len() == 1")],
     "refused generics: captures: a closure escapes", "safe 22"),
    ("a function gives a closure", PIPE, "captures",
     [(STAGES, SCALE, SCALE + "\nfn adder(k: Int) -> fn(Int) -> Int { fn(x: Int) { x + k } }"),
      (PIPE, LAST, "&& stages::map_seq([1], stages::adder(g)) == [1 + g]")],
     "refused generics: captures: a callback that is no closure and no function", "safe 22"),
    ("a generic action", PIPE, "captures", [(STAGES, SCALE, SCALE + "\naction pick<T>(x: T) -> T { x }")],
     "refused generics: stages::pick: a generic action or spec function", None),
    ("a generic type", PIPE, "captures",
     [(STAGES, SCALE, SCALE + "\nstruct Box<T> { item: T }\nfn boxed<T>(x: T) -> Box<T> { Box { item: x } }"),
      (PIPE, LAST, "&& stages::boxed(g).item == g")], "refused generics: captures: type: type", "safe 22"),
    # guards of an action
    ("the guard of the first arm holds for more", PATTERNS, "guarded", [(PATTERNS, "if x > n =>", "if x >= n =>")],
     'state ["false",0]', None),
    ("a guard is always false", PATTERNS, "guarded", [(PATTERNS, "if x == n =>", "if false =>")], 'state ["false",0]',
     None),
    ("a guard divides by zero", PATTERNS, "guarded", [(PATTERNS, "6 / (x - 1) > 3", "6 / (x - 2) > 3")],
     'state ["step"]', None),
    ("a guard that is not asked divides by zero", PATTERNS, "guarded",
     [(PATTERNS, "Kind::Small(_) =>",
       "Kind::Small(x) if 1 / 0 > x => State { ..self, at_: 8 },\n            Kind::Small(_) =>")], "safe 7", None),
]


def export(d: Path, name: str, out: str, edits: list[Edit] = []) -> None:
    """The graph of a source, with some places changed in it or in a file that it imports."""
    place = Path(PLACES[name])
    src = d / f"{Path(out).stem}_src"
    (src / place).mkdir(parents=True, exist_ok=True)
    for path in (HERE if name in OWN else ROOT / place).glob("*.spock"):
        shutil.copy(path, src / place)
    for file, old, new in edits:
        path = src / place / f"{file}.spock"
        text = path.read_text()
        if text.count(old) != 1:
            raise SystemExit(f"{file}.spock has {text.count(old)} of {old!r}")
        path.write_text(text.replace(old, new))
    r = subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=src, capture_output=True, timeout=60)
    if r.returncode or "root" not in json.loads(r.stdout):
        raise SystemExit(f"{name}.spock is no source: {r.stdout[:200]!r}")
    (d / out).write_bytes(r.stdout)


def search(d: Path, graph: str, model: str, cert: str) -> str:
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "700", cert], cwd=d,
                       capture_output=True, text=True, timeout=600, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[-1].replace("\t", " ") if lines else "nothing"


def engine(spock: Path, d: Path, graph: str, name: str, model: str) -> str:
    """The outcome of a Rust engine, in the words of ../compose/run.py."""
    r = subprocess.run([spock, "check", f"{name}.spock", "--model", model, "--json", "--no-cache", "--max-distinct",
                        "3000"], cwd=d / f"{Path(graph).stem}_src" / PLACES[name], capture_output=True, text=True,
                       timeout=600)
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


def engines(label: str, d: Path, graph: str, name: str, model: str, want: str) -> list[Row]:
    rows = []
    if SPOCK:
        says = engine(SPOCK, d, graph, name, model)
        rows.append(row(f"engine: {label}", says == want, says))
    if NARROW:
        says = engine(NARROW, d, graph, name, model)
        rows.append(row(f"narrow engine: {label}", says == ("refused" if name in GENERIC else want), says))
    return rows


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
        return [row(f"{name}::{model}", seen == want, seen),
                *engines(f"{name}::{model}", d, f"{name}.json", name, model, other or base.words(want))]

    with ThreadPoolExecutor(limited(6)) as pool:
        return [r for rows in pool.map(run, MODELS.items()) for r in rows]


READERS = "``F0.V11.Import.flatten, ``F0.V11.Compose.compose, ``F0.V11.readR"


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    return audit(d, f"{module}Audit", [module],
                 {f"{space}.{n}": READERS if re.search("(Safe|Fails|Claim|Owes)$", n) else "" for n in names})


def soundness() -> list[Row]:
    """Audit every theorem of the modules for imports, whatever model it is applied to. ../compose/run.py does it for
    the statement."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module, space in (("V11LinkImports", "F0.V11.Import"), ("V11LinkImportsDuty", "F0.V11.Import"),
                          ("V11LinkImportsCert", "F0.V11.Import"), ("V11ElabPredicate", "F0.V11")):
        text = (LANE / f"{module}.lean").read_text()
        names = re.findall(r"^theorem ([\w.']+)", text, re.M)
        if len(names) != len(re.findall(r"^\s*(?:private )?theorem [\w.']+", text, re.M)) or not names:
            raise SystemExit(f"{module} has a theorem that the audit does not see")
        rows += audit(d, f"{module}Audit", [module], {f"{space}.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11LinkImportsQuote
import V11LinkImportsCert
import V11Refuse
import CanonicalQuote
{HEADER}
namespace F0.V11.ImportControl
open F0.V11.Compose
open F0.V11.Import
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def bound(model: str) -> str:
    return f"""def file : Flat := flat% "graph.json" "{model}"
def normal : Normal := flatComposed% "graph.json" "{model}"
def context : RefineContext := flatContext% "graph.json" "{model}"
theorem same : flatten graph model = .ok file := kernel_rfl%
def scope : F0.Canonical.Coverage := (normal.scope context.steps.context.base.scope).getD .full
theorem bound : BoundQ file.graph model .finite scope normal context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""


def proof(kind: str, rest: list[str], model: str) -> str:
    """A proof of what the search says."""
    why = " ".join(rest)
    if kind == "refused" and why.startswith("imports: "):
        return f"""theorem root : SilentI graph model :=
  silentI_of_refused (why := {json.dumps(why.removeprefix("imports: "))}) kernel_rfl%
"""
    if kind in ("refused", "unread"):
        text = f"""def file : Flat := flat% "graph.json" "{model}"
theorem same : flatten graph model = .ok file := kernel_rfl%
"""
        if kind == "refused":
            return text + f"""theorem root : SilentI graph model :=
  silentI_of_flat same (silentQ_of_refused (why := {json.dumps(why)}) kernel_rfl%)
"""
        return text + f"""def normal : Normal := flatComposed% "graph.json" "{model}"
theorem root : SilentI graph model := silentI_of_flat same (silentQ_of_steps (n := normal) kernel_rfl% kernel_rfl%)
"""
    if kind == "safe":
        return bound(model) + """def states : Tree := tree% "cert.json"
theorem root : SafeI graph model .finite scope := ⟨_, same, safeQ (all := states) bound kernel_rfl%⟩
"""
    return bound(model) + """theorem root : ViolationI graph model .finite scope (trace% "cert.json")
  (.state (failure% "cert.json")) := ⟨_, same, stateQ bound kernel_rfl%⟩
"""


END = "end F0.V11.ImportControl\n"
# A kernel that runs out of memory refutes nothing.
MISMATCH = "(kernel) application type mismatch"


def changed(spec: Change) -> list[Row]:
    name, file, model, edits, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", edits)
    seen = search(d, "graph.json", model, "cert.json")
    kind, *rest = seen.split(" ")
    verdict = kind in ("safe", "state")
    short = " ".join([kind, *rest[:-1]]) if verdict else seen
    rows = [row(name, short == want, seen), *engines(name, d, "graph.json", file, model, other or base.words(short))]
    if short != want:
        return rows
    code, out = lean(d, "Control", data(model) + proof(kind, rest, model) + END)
    needs = READERS if verdict else "``F0.V11.Import.flatten"
    rows += ([(f"proof: {name}", "FAILED", out[:300])] if code
             else audit(d, "ControlAudit", ["Control"], {"F0.V11.ImportControl.root": needs}))
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    # A file without a pass stays as it is, so there is no old flat file.
    if verdict and file != PATTERNS:
        code, out = lean(d, "Old", data(model) + f"""def old : Flat := flat% "old.json" "{model}"
theorem root : flatten graph model = .ok old := kernel_rfl%
""" + END)
        seen = "kernel type mismatch" if MISMATCH in out else out[:200]
        rows.append(row(f"old flat file: {name}", bool(code) and MISMATCH in out, seen))
    return rows


# What V11LinkImportsTargets says of the open request of live, on a changed ring: does the request hold but for the
# fairness, and does every state have an arrive with a deliver to it?
DUTIES: list[tuple[str, list[Edit], bool, bool]] = [
    ("the ring as it is", [], True, True),
    ("the ring has two nodes", [(RING, "const N = 3;", "const N = 2;")], True, True),
    ("the import gives another N", [(RING, USE, USE.replace("= N", "= 2"))], False, False),
    ("the map says that all hold the token", [(RING, MAP, MAP.replace("self.has[n]", "true"))], False, False),
    ("the delivery can wait for good", WAIT, True, False),
    ("the deliveries are not fair", [(RING, FAIR, "")], True, True),
]


def duties(spec: tuple[str, list[Edit], bool, bool]) -> list[Row]:
    name, edits, owed, follows = spec
    d = OUT / ("duty_" + re.sub(r"\W+", "_", name))
    d.mkdir()
    export(d, RING, "graph.json", edits)
    search(d, "graph.json", "live", "cert.json")
    says = [str(x).lower() for x in (owed, follows)]
    code, out = lean(d, "Control", data("live") + bound("live") + f"""def states : Tree := tree% "cert.json"
def read : Occurrence := ((context.standings.map (·.1)).head?).getD ⟨0, 0⟩
def asks : Duty := (duty normal.graph model read).get kernel_rfl%
theorem root : owed context asks.refined states = {says[0]} ∧
    states.every (asks.follows "deliver" "arrive") = {says[1]} :=
  ⟨kernel_rfl%, kernel_rfl%⟩
""" + END)
    if code:
        return [(f"duty: {name}", "FAILED", out[:300])]
    [(_, good, seen)] = audit(d, "ControlAudit", ["Control"], {"F0.V11.ImportControl.root": ""})
    return [(f"duty: {name}", good, f"holds {says[0]}, follows {says[1]}, {seen}")]


# The section of V11LinkImportsControls about the predicate, beside a changed source.
CLOSURE = "fn(State { at_, box: (n, _) }, State { at_: to, box: (m, _) }: State)"
PREDICATES: list[tuple[str, list[Edit], bool]] = [
    ("the predicate as it is", [], True),
    ("the predicate reads the states in the other order",
     [(PATTERNS, CLOSURE, "fn(State { at_: to, box: (m, _) }, State { at_, box: (n, _) }: State)")], False),
    ("the predicate asks for more", [(PATTERNS, "to <= k + 2 && m", "to <= k + 1 && m")], False),
    ("a pattern that not every state matches",
     [(PATTERNS, CLOSURE, CLOSURE.replace("(n, _)", "(n, Kind::Small(_))"))], False),
]


def predicates(spec: tuple[str, list[Edit], bool]) -> list[Row]:
    name, edits, holds = spec
    d = OUT / ("predicate_" + re.sub(r"\W+", "_", name))
    d.mkdir()
    export(d, PATTERNS, "patterns.json", edits)
    search(d, "patterns.json", "guarded", "patterns_guarded.cert.json")
    section = (LANE / "V11LinkImportsControls.lean").read_text().split("def stateType")[1]
    code, out = lean(d, "Predicate", data("guarded").replace("graph.json", "patterns.json").replace(
        "import V11Refuse", "import V11ElabPredicate\nimport V11Refuse").replace("ImportControl", "ImportControls") +
        """def patterns := graph
def guarded.states : Tree := tree% "patterns_guarded.cert.json"
def stateType""" + section)
    refuted = bool(code) and MISMATCH in out and "agrees false" in out
    return [row(f"adapter: {name}", code == 0 if holds else refuted, "agrees" if not code else
                "refuted" if refuted else out[:200])]


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11LinkImportsSearch\ndef main := F0.V11.Search.mainI\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [pool.submit(theorems, "V11LinkImportsTargets", "F0.V11.ImportTargets"),
                  pool.submit(theorems, "V11LinkImportsControls", "F0.V11.ImportControls"), pool.submit(soundness)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        facts = [pool.submit(duties, s) for s in DUTIES] + [pool.submit(predicates, s) for s in PREDICATES]
        rows += [r for f in sources + facts + proved for r in f.result()]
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

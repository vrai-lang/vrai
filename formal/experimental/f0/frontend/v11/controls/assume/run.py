"""Controls of the assumptions: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches every model of assume.spock, linked.spock and unbounded.spock and the cheap targets of the corpus, and
  compares the result with MODELS and TARGETS. It does so for `eval`, and for `evalU`, which has no limit for a range
  and `maps`. With SPOCK it compares the Rust engine as well. That is
  observed evidence and never a verdict;
- compiles the modules of MODULES beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves that the changed model has no result, or the other result it has then,
  and that the old model is not what the changed source reads as;
- does the same to the two corpus models with large sets (PAST);
- checks that the statement rests on no evidence checker, and that this check notices one.

wide.py proves the corpus models that take longer.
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

# What the search says of each model, and the engine if it says something else. The engine names the function that
# fails and not its place, so its answer has none.
MODELS: dict[tuple[str, str], tuple[str, str | None]] = {
    ("assume", "checked"): ("checked", None), ("assume", "repeated"): ("checked", None),
    ("assume", "false_first"): ("false 0", None), ("assume", "false_third"): ("false 2", None),
    ("assume", "false_twice"): ("false 1", None), ("assume", "fault_first"): ("fault 0", None),
    ("assume", "fault_second"): ("fault 1", None), ("assume", "fault_overflow"): ("fault 0", None),
    ("assume", "fault_choose"): ("fault 2", None), ("assume", "fault_key"): ("fault 0", None),
    ("assume", "past_budget"): ("false 2", None), ("assume", "past_range"): ("checked", None),
    # The engine refuses at its own limit.
    ("assume", "past_limit"): ("gap 1", "refused"),
    ("assume", "false_before_limit"): ("false 0", None), ("assume", "derived"): ("false 0", None),
    ("assume", "derived_list"): ("false 0", None), ("assume", "single"): ("checked", None),
    ("assume", "quantified"): ("checked", None), ("assume", "expects_ok"): ("checked", None),
    ("assume", "expects_false"): ("false 1", None),
    # The engine checks the states of this one.
    ("assume", "with_states"): ("refused no states for init", "checked"),
    ("linked", "across"): ("checked", None), ("linked", "across_false"): ("false 2", None),
}
UNBOUNDED = {
    "doubles": "checked", "short": "checked", "last_false": "false 1", "open_end": "checked", "last_overflows": "fault 1",
    "last_divides": "fault 0", "false_first": "false 0", "fault_first": "fault 0", "no_numbers": "checked",
    "far": "checked", "far_overflows": "fault 0", "tables": "checked", "tables_short": "false 1",
    "tables_last": "fault 0", "tables_first": "fault 0",
}
MODELS |= {("unbounded", m): (means, None) for m, means in UNBOUNDED.items()}
# Nothing can list 2^62 numbers, so the proofs of V11AssumeUnboundedControls are about these. The engine refuses the range.
UNLISTED = {("unbounded", "far"), ("unbounded", "far_overflows")}
MODELS |= {k: (MODELS[k][0], "refused") for k in UNLISTED}
TARGETS: dict[tuple[str, str], tuple[str, str | None]] = {
    ("car_talk_puzzle", "model_1"): ("checked", None), ("simple_math", "seven_values"): ("checked", None),
    ("car_talk_puzzle", "model_2"): ("checked", None), ("sums_even", "mc"): ("checked", None),
}
# wide.py proves these three. The search takes long, so only the engine is asked here.
PROVED_WIDE = [("stones", "forty_pounds"), ("transitive_closure", "up_to_three"), ("reachability_test", "all_graphs")]
MODULES = [("V11AssumeControls", "F0.V11.AssumeControls"), ("V11AssumeTargets", "F0.V11.AssumeTargets"),
           ("V11AssumeUnboundedControls", "F0.V11.AssumeUnbounded"), ("V11AssumeBreaks", "F0.V11.AssumeWide")]

LIST = "    assumptions = [yes, also, low, guarded, colors, longest];"


def beside(setting: str) -> list[tuple[str, str]]:
    return [(LIST, f"{LIST}\n    {setting};")]


def listing(value: str) -> list[tuple[str, str]]:
    return [(LIST, f"    assumptions = {value};")]


# Name, file that has the model, model, file to change, text to replace and its replacement, then the result that the
# search has, and the engine if it says something else.
Change = tuple[str, str, str, str, list[tuple[str, str]], str, str | None]
SETTINGS = ["invariants = [State::small]", "inductive = [State::small]", "step_properties = [State::rises]",
            "constraints = [State::small]", "step_constraints = [State::rises]", "properties = []", "fairness = []",
            "rankings = []", "symmetry = [Color]", "deadlock = false", "terminal = State::small",
            "hidden = [State::stay]", "invariants = []", "view = State::small", "refines = []", "speed = 3"]
# The engine takes an empty list of requests, as it takes no setting. The v1.0 plan refuses one, and so does this.
ACCEPTED = {"refines = []": "checked"}
EXPECTS = ["assumption(no)", "empty_init", "step_property", "invariant(State::small)", "property", "ok()"]
UNREAD = "refused models: F0.Models.Error."
# Two types whose method says which one a name stands for. `Un` is the only value of the first.
KINDS = ("type Color;\ntype U = | Un;\nstruct Z { a: Int }\nimpl U { fn low(self) -> Bool { false } }\n"
         "impl Z { fn low(self) -> Bool { true } }\n")
SOURCES: list[Change] = [
    ("set predicates capture both enclosing binders", "assume", "checked", "assume",
     [("    N + 1 == 5\n", """    let n = N;
    {1, 2}.all(fn(x: Int) { {2, 3}.any(fn(y: Int) { x + y == n }) })
""")], "checked", None),
    ("set predicates can fail on a later element", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {1, 2}.all(fn(x: Int) { x < 2 })\n")], "false 1", None),
    ("set predicates skip a fault after a witness", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {1, 0}.any(fn(x: Int) { N / (1 - x) > 1 })\n")], "checked", None),
    ("set predicates propagate a fault before a witness", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {1, 0}.any(fn(x: Int) { N / x > 1 })\n")], "fault 1", None),
    ("set predicates use the declared function", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {2, 3}.any(takes)\n")], "false 1", None),
    ("set predicates on empty sets never call the function", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    let xs: Set<Int> = {}; xs.all(takes) && !xs.any(takes)\n")], "checked", None),
    ("set predicates traverse an identity comprehension", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {x for x in {1, 2}}.all(fn(x: Int) { x < N })\n")], "checked", None),
    ("set predicates see a counterexample in a type domain", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {x for x: Bool}.all(fn(b) { !b })\n")], "false 1", None),
    ("set predicates stop before a fault in the identity domain", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {x for x in {1, 0}}.any(fn(y) { N / (1 - y) > 1 })\n")], "checked", None),
    ("set predicates sort the image before taking a witness", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {1 - x for x in {0, 1}}.any(fn(y) { N / y > 1 })\n")], "fault 1", None),
    ("set predicates visit sequence elements in set order", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    [x for x in [1, 0]].elements().any(fn(y) { N / y > 1 })\n")], "fault 1", None),
    ("set predicates finish filtering before a witness", "assume", "checked", "assume",
     [("    N + 1 == 5\n", "    {x for x in {0, 1} if N / (1 - x) > 1}.any(fn(y) { y == 0 })\n")],
     "fault 1", None),
    ("the list is empty", "assume", "checked", "assume", listing("[]"), "refused no assumptions", None),
    ("there is no list", "assume", "checked", "assume", [(LIST + "\n", "")], "refused no assumptions", None),
    ("there is an init", "assume", "checked", "assume", beside("init = State::zero"),
     "refused no states for init", None),
    ("there is a next", "assume", "checked", "assume", beside("next = State::stay"),
     "refused no states for next", None),
    ("there is an init and no list", "assume", "checked", "assume", [(LIST, "    init = State::zero;")],
     "refused no states for init", None),
    ("there are states", "assume", "checked", "assume", beside("init = State::zero;\n    next = State::stay"),
     "refused no states for init", "checked"),
    *((f"there is also {s}", "assume", "checked", "assume", beside(s),
       f"refused no states for {s.split()[0]}", ACCEPTED.get(s)) for s in SETTINGS),
    *((f"the model expects {e}", "assume", "checked", "assume", beside(f"expect = {e}"),
       "refused expect without states", None) for e in EXPECTS),
    ("a function has a parameter", "assume", "checked", "assume", listing("[yes, takes]"),
     "refused predicate signature", None),
    ("a function gives a number", "assume", "checked", "assume", listing("[yes, counts]"),
     "refused predicate signature", None),
    ("there is no such function", "assume", "checked", "assume", listing("[yes, nothing]"),
     "refused unknown name nothing", None),
    ("an entry is a method", "assume", "checked", "assume", listing("[yes, State::small]"),
     "refused assumption name", None),
    # The loader takes bare names only, also in a model with states.
    ("an entry has a type before it", "assume", "checked", "assume", listing("[yes, State::holds]"),
     "refused assumption name", "checked"),
    ("an entry is a call", "assume", "checked", "assume", listing("[yes()]"), "refused assumption name", None),
    ("an entry is a formula", "assume", "checked", "assume", listing("[N == 4]"), "refused assumption name", None),
    ("a let binds the name of a constructor", "assume", "checked", "assume",
     [("type Color;\n", KINDS),
      ("    N + 1 == 5\n", "    let p = (Un, 1); let Un = Z { a: 1 }; let (Un, y) = p; Un.low()\n")],
     "false 1", None),
    ("a let binds a name and then a constructor", "assume", "checked", "assume",
     [("type Color;\n", KINDS.replace("Un;", "un;") + "type V = | un;\n"),
      ("    N + 1 == 5\n", "    let p = (Z { a: 1 }, U::un); let (un, un) = p; un.low()\n")],
     "refused repeated name at 789", "false"),
    ("an arm has a field with the name of a constructor", "assume", "checked", "assume",
     [("type Color;\n", "type Color;\ntype E = | A | B;\nstruct W { A: E }\n"),
      ("    N + 1 == 5\n", "    match (W { A: B }) { W { A } => true, _ => false }\n")], "false 1", None),
    ("the list is there twice", "assume", "checked", "assume", [(LIST, f"{LIST}\n{LIST}")],
     UNREAD + "duplicateEntry", None),
    ("a constant has no value", "assume", "checked", "assume", [("    const LOW = 3;\n" + LIST, LIST)],
     UNREAD + "missingConst", None),
    ("a value is for no constant", "assume", "checked", "assume", beside("const Q = 3"),
     UNREAD + "unknownConst", None),
    ("a constant is out of its range", "assume", "checked", "assume",
     [("    const LOW = 3;\n" + LIST, "    const LOW = 9;\n" + LIST)], "refused stop: constant LOW", None),
    ("a constant is undefined", "assume", "checked", "assume",
     [("    const LOW = 3;\n" + LIST, "    const LOW = 1 / 0;\n" + LIST)], "refused stop: constant LOW", None),
    ("a type has no atoms", "assume", "checked", "assume",
     [("    type Color = {red, green};\n    const N = 4;\n    const LOW = 3;\n" + LIST,
       "    const N = 4;\n    const LOW = 3;\n" + LIST)], "refused atom domain", None),
    ("an assumption of the corpus becomes false", "simple_math", "seven_values", "simple_math",
     [("fn a_disjunction_is_no_conjunction() -> Bool {\n",
       "fn a_disjunction_is_no_conjunction() -> Bool {\n    1 == 2 && ")],
     "false 1", None),
    ("an assumption of the corpus becomes undefined", "simple_math", "seven_values", "simple_math",
     [("fn a_disjunction_is_no_conjunction() -> Bool {\n",
       "fn a_disjunction_is_no_conjunction() -> Bool {\n    1 / 0 == 1 && ")], "fault 1", None),
    ("the first assumption becomes false", "assume", "checked", "assume",
     [("fn yes() -> Bool {\n    N == 4", "fn yes() -> Bool {\n    N == 3")], "false 0", None),
    ("a constant changes", "assume", "checked", "assume",
     [("    const N = 4;\n    const LOW = 3;\n" + LIST, "    const N = 6;\n    const LOW = 3;\n" + LIST)],
     "false 0", None),
    ("the atoms change", "assume", "checked", "assume",
     [("    type Color = {red, green};\n    const N = 4;\n    const LOW = 3;\n" + LIST,
       "    type Color = {red, green, blue};\n    const N = 4;\n    const LOW = 3;\n" + LIST)], "false 4", None),
    ("the range is longer", "assume", "checked", "assume",
     [("(0..4096).len() == 4096", "(0..5000).len() == 5000")], "checked", None),
    ("the longer range is one short", "assume", "checked", "assume",
     [("(0..4096).len() == 4096", "(0..4999).len() == 5000")], "false 5", None),
    ("two entries change places", "assume", "false_third", "assume",
     [("[yes, also, no, yes]", "[yes, no, also, yes]")], "false 1", None),
    ("the false entry is gone", "assume", "false_third", "assume", [("[yes, also, no, yes]", "[yes, also, yes]")],
     "checked", None),
    ("the other file changes", "linked", "across", "facts", [("LIMIT < 10", "LIMIT < 3")], "false 0", None),
    ("the constant of the other file changes", "linked", "across", "linked",
     [("const LIMIT = 3;", "const LIMIT = 12;")], "false 0", None),
]

# Changes of the corpus models with large sets: name, file, model, replacements, and what the changed source
# means. The engine must say the same. For a range, the number at which it stops. For tables, whether the first one
# decides, which is proved here. The other results for tables take as long as wide.py, and are observed only.
Past = tuple[str, str, str, list[tuple[str, str]], str, int | None]
T1, TOP = "{ even(x + x) }", "const MAX_NAT = 1_000_000;"
FILTER = "if sum(b, pieces()) == N\n"
PAST: list[Past] = [
    ("the last number is left out", "sums_even", "mc", [(TOP, "const MAX_NAT = 999_999;")], "checked", None),
    ("the range is open", "sums_even", "mc", [("0..=MAX_NAT", "0..MAX_NAT")], "checked", None),
    ("the first number is left out", "sums_even", "mc", [("0..=MAX_NAT", "1..=MAX_NAT")], "checked", None),
    ("the last number is false", "sums_even", "mc", [(T1, "{ x != MAX_NAT && even(x + x) }")], "false 1", 1000000),
    ("the last sum overflows", "sums_even", "mc", [(T1, "{ even(x + x + 9223372036852775808) }")], "fault 1", 1000000),
    ("the last number divides by zero", "sums_even", "mc",
     [(T1, "{ even(x + x) && (x < MAX_NAT || 1 / (x - MAX_NAT) == 0) }")], "fault 1", 1000000),
    ("a number in between divides by zero", "sums_even", "mc",
     [(T1, "{ x < 600000 || 1 / (x - 600000) == 0 }")], "fault 1", 600000),
    ("every sum is odd", "sums_even", "mc", [(T1, "{ even(x + x + 1) }")], "false 1", 0),
    ("a sum in between is false", "sums_even", "mc", [(T1, "{ even(x + x) && x + x != 1000 }")], "false 1", 500),
    ("a solution is dropped", "car_talk_puzzle", "model_2", [("            [1, 2, 6, 6],\n", "")], "false 0", None),
    ("a solution is forged", "car_talk_puzzle", "model_2", [("[1, 3, 5, 6],", "[1, 3, 5, 6],\n[1, 4, 4, 6],")],
     "false 0", None),
    ("a solution changes", "car_talk_puzzle", "model_2", [("[1, 2, 4, 8]", "[1, 2, 4, 9]")], "false 0", None),
    ("equal pieces are left out", "car_talk_puzzle", "model_2", [("b[i] <= b[j]", "b[i] < b[j]")], "false 0", None),
    ("sides may share a piece", "car_talk_puzzle", "model_2", [("(s & t).is_empty() &&", "")], "checked", None),
    ("the filter is undefined at the first table", "car_talk_puzzle", "model_2",
     [(FILTER, "if 1 / (sum(b, pieces()) - 4) >= 0 && sum(b, pieces()) == N\n")], "fault 0", 0),
    ("the filter is undefined at the last table", "car_talk_puzzle", "model_2",
     [(FILTER, "if 1 / (60 - sum(b, pieces())) >= 0 && sum(b, pieces()) == N\n")], "fault 0", None),
    ("a break that is no solution is undefined", "car_talk_puzzle", "model_2",
     [("{ b for b in breaks() if is_solution(b) }", "{ b for b in breaks() if 1 / (b[1] - 3) <= 1 && is_solution(b) }")],
     "fault 0", None),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def folder(name: str) -> tuple[Path, Path]:
    """Where the files of an entry are, and their place in an export."""
    here = name in ("assume", "linked", "unbounded")
    return (HERE, Path("controls/assume")) if here else (ROOT / "spock/specs", Path("spock/specs"))


def export(d: Path, name: str, out: str, changed: str = "", edits: list[tuple[str, str]] = []) -> None:
    """The graph of a source with the files it uses, one of them changed."""
    source, place = folder(name)
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in source.glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    if changed:
        text = (source / f"{changed}.spock").read_text()
        for old, new in edits:
            if text.count(old) != 1:
                raise SystemExit(f"{changed}.spock has {text.count(old)} of {old!r}")
            text = text.replace(old, new)
        (d / "src" / place / f"{changed}.spock").write_text(text)
    (d / out).write_bytes(subprocess.run([DUMP, str(place / f"{name}.spock")], cwd=d / "src", check=True,
                                         capture_output=True, timeout=60).stdout)


def search(d: Path, graph: str, model: str, *flags: str) -> tuple[str, list[list[str]]]:
    """The result, as in MODELS, and what each assumption that was evaluated is: its occurrence, name and answer. With
    the flag `meant` it is by `evalU`."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, *flags], cwd=d, capture_output=True, text=True,
                       timeout=600, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = [x.split("\t") for x in (r.stdout + r.stderr).strip().splitlines()]
    kind, *rest = lines[-1]
    if kind in ("false", "fault", "gap"):
        kind += " " + rest[0]
    elif kind == "refused":
        kind += " " + re.sub(r"^(admission|gap): ", "", rest[0])
    return kind, [x[1:4] for x in lines[:-1] if x[0] == "assumption"]


def engine(d: Path, name: str, model: str) -> str:
    """The outcome of the Rust engine in the words of MODELS, without a place in the list."""
    r = subprocess.run([SPOCK, "check", f"{name}.spock", "--model", model, "--json", "--no-cache"],
                       cwd=d / "src" / folder(name)[1], capture_output=True, text=True, timeout=600)
    found = [x for x in map(json.loads, (x for x in r.stdout.splitlines() if x.startswith("{"))) if "outcome" in x]
    if len(found) != 1 or found[0]["trace"]:
        return "unclear"
    outcome = found[0]["outcome"]
    kind, message = outcome["kind"], outcome.get("message", "")
    if kind == "error":
        # A constant is evaluated before any assumption.
        undefined = outcome.get("cause") == "undefined" and not message.startswith("evaluating the constant")
        return "fault" if undefined else "refused"
    return {"ok": "checked", "assumption": "false"}.get(kind, kind)


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    listed = set()
    for name in sorted({name for name, _ in [*MODELS, *TARGETS]}):
        export(d, name, f"{name}.json")
        if name in ("assume", "linked", "unbounded"):
            listed |= {(name, m) for m in json.loads((d / f"{name}.json").read_text())["models"]}
    if listed != set(MODELS):
        raise SystemExit(f"MODELS and the sources differ: {listed ^ set(MODELS)}")

    def run(job: tuple[tuple[str, str], tuple[str, str | None]]) -> list[Row]:
        (name, model), (want, other) = job
        rows = []
        for label, flags in (("", []), ("meant: ", ["meant"])) if (name, model) not in UNLISTED else ():
            kind, _ = search(d, f"{name}.json", model, *flags)
            rows.append((f"{label}{name}::{model}", "ok" if kind == want else "FAILED", kind))
        if SPOCK:
            says = engine(d, name, model)
            rows.append((f"engine: {name}::{model}", "ok" if says == (other or want.split()[0]) else "FAILED", says))
        return rows

    wide = []
    for name, model in PROVED_WIDE if SPOCK else []:
        export(d, name, f"{name}.json")
        says = engine(d, name, model)
        wide.append((f"engine: {name}::{model}", "ok" if says == "checked" else "FAILED", says))
    with ThreadPoolExecutor(limited(6)) as pool:
        return wide + [row for rows in pool.map(run, [*MODELS.items(), *TARGETS.items()]) for row in rows]


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: "``F0.V11.readA" if n.endswith("Bound") else "" for n in names}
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
    for module, path in (("V11AssumeEval", LANE), ("V11Assume", LANE), ("V11AssumeCert", LANE), ("V11AssumeRules", LANE),
                         ("AssumeStatementV11", LANE.parent / "statement_v11")):
        rows += audit(d, f"{module}Audit", [module], {n: "" for n in declared((path / f"{module}.lean").read_text())})
    return rows


def declared(text: str) -> list[str]:
    """The full names of the theorems in a file. Private ones are audited with those that use them."""
    spaces, names = [], []
    for word, name in re.findall(r"^(namespace|end|theorem) ([\w.]+)", text, re.M):
        if word == "namespace":
            spaces.append(name)
        elif word == "end":
            spaces.remove(name)
        else:
            names.append(".".join([*spaces, name]))
    return names


def data(model: str) -> str:
    return f"""import V11AssumeQuote
import V11AssumeCert
import CanonicalQuote
{HEADER}
namespace F0.V11
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


CONTEXT = """def context : AssumeContext := assume% "graph.json" "{model}"
theorem same : readA graph model = .ok context := kernel_rfl%
"""


def proof(model: str, want: str, lines: list[list[str]]) -> str:
    """The proof of a result, from the lines that the search printed."""
    kind, *rest = want.split()
    if kind == "refused":
        why = re.sub(r" at \d+$", "", want.removeprefix("refused ").removeprefix("stop: constant "))
        if want.startswith(UNREAD) or why == "atom domain" or why.startswith("unknown name"):
            return "theorem root : SilentA graph model := silent_of_unreadA kernel_rfl%\n"
        return f"theorem root : SilentA graph model := silent_of_refusedA (why := {json.dumps(why)}) kernel_rfl%\n"
    text = CONTEXT.format(model=model)
    if kind == "gap":
        return text + f"""theorem root : SilentA graph model :=
  silent_of_blocked (i := {rest[0]}) (why := "set budget") same kernel_rfl%
"""
    verdict = {"true": "holds", "false": "fails", "undefined": "faults"}
    listed = ", ".join(f"⟨⟨{at.replace('.', ', ')}⟩, {json.dumps(name)}, .{verdict[says]}⟩" for at, name, says in lines)
    result = {"checked": ".assumptionsChecked", "false": f"(.assumptionFalse {''.join(rest)})",
              "fault": f"(.assumptionFault {''.join(rest)})"}[kind]
    return text + f"""theorem root : AssumeA graph model {result} :=
  assumeA (ev := [{listed}]) same kernel_rfl%
"""


def changed(spec: Change) -> list[Row]:
    name, file, model, target, edits, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", target, edits)
    kind, lines = search(d, "graph.json", model)
    good = kind == want or want == "refused atom domain" and kind.startswith(want)
    rows = [(name, "ok" if good else "FAILED", kind)]
    if SPOCK:
        says = engine(d, file, model)
        rows.append((f"engine: {name}", "ok" if says == (other or want.split()[0]) else "FAILED", says))
    if not good:
        return rows
    code, out = lean(d, "Control", data(model) + proof(model, want, lines) + "end F0.V11\n")
    rows += [(f"proof: {name}", "FAILED", out[:300])] if code else audit(d, "ControlAudit", ["Control"],
                                                                      {"F0.V11.root": "``F0.V11.readA"})
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    rows.append(old_model(d, name, model))
    return rows


def old_model(d: Path, name: str, model: str) -> Row:
    """The changed source does not read as the old model, so no proof about that one serves."""
    code, out = lean(d, "Old", data(model) + f"""def old : AssumeContext := assume% "old.json" "{model}"
theorem root : readA graph model = .ok old := kernel_rfl%
end F0.V11
""")
    seen = code != 0 and "(kernel)" in out
    return f"old model: {name}", "ok" if seen else "FAILED", "kernel type mismatch" if seen else out[:200]


def by_range(want: str, at: int | None) -> str:
    """The proof of a result of sums_even by the rules for ranges."""
    before = "(AssumeContext.BeforeU.none.next (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl))"
    kind, *_ = want.split()
    if kind == "checked":
        rule, result, joined = "all_range rfl rfl kernel_rfl%", ".assumptionsChecked", f"checkedU same rfl ({before}.next"
    else:
        name, joined = ("fails", "failsU") if kind == "false" else ("faults", "faultsU")
        rule = f"all_range_{name} {at} rfl rfl (by decide) kernel_rfl% kernel_rfl%"
        result, joined = f"(.assumption{kind.capitalize()} 1)", f"({joined} same {before}"
    return f"""theorem root : AssumeU graph model {result} :=
  {joined} (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans ({rule})) rfl))
"""


def by_first_table() -> str:
    """The proof that model_2 of car_talk_puzzle is undefined, from the first of its tables."""
    file = '"graph.json" "model_2" 2'
    columns = ", ".join(f"column% {file} {i}" for i in range(4))
    ints = lambda n: "[" + ", ".join(f".int {k}" for k in range(1, n + 1)) + "]"  # noqa: E731
    return f"""def keep (t : V) : SourceSem.Res V := evalU context.prog (budget - 10) [t] (keep% {file})
theorem fault : sift keep [{columns}] [] = .fault :=
  sift_fault (sift_fault (sift_fault (sift_fault (f := keep) (rest := [])
    (done := (([] ++ [entry% {file} 0 0]) ++ [entry% {file} 1 0]) ++ [entry% {file} 2 0]) kernel_rfl%)))
theorem breaks : evalU context.prog (budget - 7) [] (.call 2 []) = .fault :=
  (evalU_nullary rfl).trans (evalU_op_fault (collect_maps_fault (keys := {ints(4)}) (vals := {ints(15)})
    kernel_rfl% kernel_rfl% kernel_rfl% fault))
theorem solutions : evalU context.prog (budget - 4) [] (.call 5 []) = .fault :=
  (evalU_nullary rfl).trans (evalU_op_fault (evalU_collect_fault breaks))
theorem prints : evalU context.prog budget [] (.call 9 []) = .fault :=
  (evalU_nullary rfl).trans (evalU_op_fault (evalU_op_fault (evalU_collect_fault solutions)))
theorem root : AssumeU graph model (.assumptionFault 0) := faultsU same .none (AssumeContext.atU_of rfl prints rfl)
"""


def past(spec: Past) -> list[Row]:
    name, file, model, edits, want, at = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    export(d, file, "old.json")
    export(d, file, "graph.json", file, edits)
    kind, _ = search(d, "graph.json", model, "meant")
    rows = [(f"past: {name}", "ok" if kind == want else "FAILED", kind)]
    if SPOCK:
        says = engine(d, file, model)
        rows.append((f"engine: {name}", "ok" if says == want.split()[0] else "FAILED", says))
    ranged = file == "sums_even"
    if ranged or at is not None:
        text = data(model) + CONTEXT.format(model=model)
        code, out = lean(d, "Control", text + (by_range(want, at) if ranged else by_first_table()) + "end F0.V11\n")
        rows += [("", "FAILED", out[:300])] if code else audit(d, "ControlAudit", ["Control"],
                                                              {"F0.V11.root": "``F0.V11.readA"})
        rows[-1] = (f"proof: {name}", *rows[-1][1:])
        if ranged and want != "checked":
            code, out = lean(d, "Checked", text + by_range("checked", None) + "end F0.V11\n")
            rows.append((f"no proof that it is true: {name}", "ok" if code and "(kernel)" in out else "FAILED",
                         "refused by the kernel" if code else "proved"))
    rows.append(old_model(d, name, model))
    return rows


# The modules of the lane that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step",
           "V11Refine", "V11AssumeEval", "V11Assume"]


def statement() -> list[Row]:
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import AssumeStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Line then throwError "the statement knows evidence"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no evidence checker", "ok" if code == 0 else "FAILED", out[:200] or "clean")]
    for module in ("V11AssumeCert", "V11AssumeRules", "V11AssumeSearch", "V11AssumeQuote"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED",
                     "noticed" if seen else out[:200]))
    code, out = lean(d, "Search", "import V11AssumeSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(("audit: search import", "ok" if code and seen else "FAILED", "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11AssumeSearch\ndef main := F0.V11.Search.mainA\n")
    rows = models()
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [*(pool.submit(theorems, *m) for m in MODULES), pool.submit(soundness), pool.submit(statement)]
        sources = [*(pool.submit(changed, s) for s in SOURCES), *(pool.submit(past, s) for s in PAST)]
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

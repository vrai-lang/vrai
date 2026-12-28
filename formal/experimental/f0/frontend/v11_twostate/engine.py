"""Compare the reader with the Rust engine: each verdict, and each witness in both directions.

    python3 -B engine.py BUILD OUT LEAN DUMP SPOCK [families]

SPOCK is the spock binary. BUILD, LEAN and DUMP are as for run.py, and OUT must not exist yet. It compares

- the properties of run.py, whose Lean answers run.py pins;
- FORMULAS formulas made by one seeded generator from predicates of a state and of a step, named formulas, `!`, the
  Boolean connectives, the temporal operators and binders, each on a clock with a choice, with and without fairness.

The engine stops at the first property that fails, so it is asked about one property at a time. For each property that the
reader here judges:

- the verdicts must be the same;
- the lasso that Lean gives must break the property for the engine. The engine cannot be given a lasso, so it checks a
  model that has exactly that behavior: the states of the lasso in order, with weak fairness of its one action;
- the trace that the engine gives must break the property for Lean (`V11TwoSearch replay`).

With `families` it compares clocks under weak and strong families of fair actions instead. The kernel checks
the controls in V11TwoFamilyControls.

What Lean leaves open is not compared: no claim is about it. What either side says is observed evidence and no verdict;
the kernel checks the controls in V11TwoControls.
"""
import json
import random
import re
import runpy
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
run = runpy.run_path(str(HERE / "run.py"))
Lane, ROOT, GRAPHS, limited, models = (run[x] for x in ("Lane", "ROOT", "GRAPHS", "limited", "models"))
SPOCK = Path(sys.argv[5]).resolve()
# The kinds by which the engine says that a property fails. A part without a temporal operator is checked as safety.
BROKEN = ("property", "invariant", "step_property")
FORMULAS, CHUNK, SEED = 600, 100, 824
PROPERTIES = re.compile(r"properties = \[(.*?)\];", re.S)
Trace = tuple[list[int], int | None]  # the hour of each state, and the place that the last one steps back to


def fair_on(text: str, model: str, trace: Trace) -> Trace:
    """For a part that is checked as safety the engine shows a finite path, and says that no fairness matters for it.
    In a model with a fairness that path goes on as a behavior by the clock's own step, which every model with a fairness
    here can take, since its clock has three hours."""
    hours, back = trace
    body = re.search(rf"^model {model} \{{\n(.*?)^\}}", text, re.M | re.S)
    if back is not None or not body or "fairness" not in body[1]:
        return trace
    if max(hours) > 3:
        raise SystemExit(f"a finite path of a fair clock that is not of three hours: {model} {trace}")
    on = list(hours)
    while on[-1] % 3 + 1 not in on:
        on.append(on[-1] % 3 + 1)
    to = max(i for i, h in enumerate(on) if h == on[-1] % 3 + 1)
    return on, to


def source(graph: str) -> str:
    entry, edits = GRAPHS[graph]
    text = (ROOT / entry).read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{entry} has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    return text


def block(text: str, model: str) -> tuple[int, int, list[str]]:
    """Where the `properties` setting of a model is, and its entries."""
    start = re.search(rf"^model {model} \{{$", text, re.M)
    found = start and PROPERTIES.search(text, start.end())
    if not found:
        raise SystemExit(f"no properties of {model}")
    return found.start(), found.end(), [x.strip() for x in found[1].split(",") if x.strip()]


def check(d: Path, text: str, model: str) -> tuple[str, Trace | None, str]:
    """What the engine says: the kind of the outcome, its trace, and the report."""
    d.mkdir(parents=True)
    (d / "m.spock").write_text(text)
    r = subprocess.run([SPOCK, "check", "m.spock", "--model", model, "--json", "--no-cache"], cwd=d,
                       capture_output=True, text=True, timeout=120)
    reports = [json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")]
    if len(reports) != 1:
        return "no report", None, " ".join((r.stdout + r.stderr).split())[:300]
    report = reports[0]
    trace = report.get("trace")
    found = ([x["state"]["hr"] for x in trace], report.get("back_to")) if trace else None
    return report["outcome"]["kind"], found, json.dumps(report["outcome"])[:300]


def one_property(text: str, model: str, index: int) -> str:
    start, end, names = block(text, model)
    return f"{text[:start]}properties = [{names[index]}];{text[end:]}"


def without_stutters(trace: Trace) -> Trace:
    """The same behavior for a formula, which no repeated state changes."""
    hours, back = trace
    out: list[int] = []
    place = []
    for h in hours:
        if not out or out[-1] != h:
            out.append(h)
        place.append(len(out) - 1)
    if back is None:
        return out, None
    to = place[back]
    while len(out) - 1 > to and out[-1] == out[to]:
        out.pop()
    return out, None if len(out) - 1 == to else to


def only(text: str, name: str, trace: Trace) -> str:
    """A model whose one fair behavior is the lasso, with the property `name`. The place in the lasso is a second field,
    which no formula reads."""
    hours, back = without_stutters(trace)
    last = len(hours) - 1
    after = [*hours[1:], hours[back if back is not None else last]]
    chain = "".join(f"if self.pos == {i} {{ {h} }} else " for i, h in enumerate(after[:-1]))
    hour = f"{chain}{{ {after[-1]} }}" if chain else str(after[-1])
    stop = f"        require self.pos != {last};\n" if back is None else ""
    text = text[:re.search(r"^model ", text, re.M).start()]
    text, n = re.subn(r"(struct State \{\n    hr: [^\n]*\n)", rf"\g<1>    pos: 0..={last},\n", text)
    init = f"action init() -> State {{\n        State {{ hr: {hours[0]}, pos: 0 }}\n    }}"
    step = (f"action next(self) -> State {{\n{stop}        State {{ hr: {hour}, pos: if self.pos != {last} "
            f"{{ self.pos + 1 }} else {{ {back or 0} }} }}\n    }}")
    text, i = re.subn(r"action init\(\)[^\n]*\{\n.*?\n    \}", lambda _: init, text, count=1, flags=re.S)
    text, j = re.subn(r"action next\(self\)[^\n]*\{\n.*?\n    \}", lambda _: step, text, count=1, flags=re.S)
    if (n, i, j) != (1, 1, 1):
        raise SystemExit(f"cannot restrict the model: {(n, i, j)}")
    return (f"{text}model only {{\n    init = State::init;\n    next = State::next;\n"
            f"    fairness = [weakly_fair(State::next)];\n    properties = [{name}];\n    deadlock = false;\n}}\n")


def as_lean(trace: Trace) -> dict:
    hours, back = trace
    return {"states": [{"k": 0, "a": [h]} for h in hours], "back": back}


def of_lean(lasso: dict) -> Trace:
    return [s["a"][0] for s in lasso["states"]], lasso["back"]


def compare(lane: "Lane", d: Path, graph: str, model: str, text: str, said: dict[str, str], cert: Path,
            label: str) -> tuple[list[str], Counter]:
    """Every property of the model that Lean judges, against the engine. `said` is what the search printed."""
    _, _, names = block(text, model)
    lassos = json.loads(cert.read_text())["properties"] if cert.exists() else {}
    wrong: list[str] = []
    count: Counter = Counter()
    engine_traces = {}

    def one(item: tuple[str, str]) -> None:
        key, lean = item
        index = int(key.split(".")[1])
        name = names[index]
        word = lean.split()[0]
        here = d / f"{label}_{index}"
        kind, trace, report = check(here / "engine", one_property(text, model, index), model)
        tell = f"{label} {key} {name}: Lean {lean}, engine {kind}"
        if word not in ("holds", "refuted"):
            count[f"open ({word})"] += 1
            return
        count["compared"] += 1
        if word == "holds":
            count["holds"] += 1
            if kind != "ok":
                wrong.append(f"FALSE HOLDS? {tell} {trace or report}")
            return
        count["refuted"] += 1
        if kind not in BROKEN or trace is None:
            wrong.append(f"FALSE REFUTED? {tell} {report}")
            return
        engine_traces[key] = fair_on(text, model, trace)
        count["finite paths made fair"] += engine_traces[key] != trace
        mine = of_lean(lassos[key]["lasso"])
        again, _, report = check(here / "lasso", only(text, name, mine), "only")
        count["lassos of Lean given to the engine"] += 1
        if again not in BROKEN:
            wrong.append(f"WITNESS {tell}: the engine says {again} of Lean's lasso {mine}, its own is {trace} {report}")

    with ThreadPoolExecutor(limited(8)) as pool:
        list(pool.map(one, said.items()))
    if engine_traces:
        file = d / f"{label}.lassos.json"
        file.write_text(json.dumps([{"key": k, "lasso": as_lean(t)} for k, t in engine_traces.items()]))
        r = subprocess.run([lane.lean, "-j1", "--run", lane.lib / "Run.lean", "replay", graph, model, file], cwd=d,
                           capture_output=True, text=True, timeout=600, env=lane.environment(d))
        replayed = dict(x.split("\t")[1:] for x in r.stdout.splitlines() if x.startswith("replayed\t"))
        for key, trace in engine_traces.items():
            count["traces of the engine given to Lean"] += 1
            if replayed.get(key) != "true":
                wrong.append(f"WITNESS {label} {key} {names[int(key.split('.')[1])]}: Lean says {replayed.get(key)} of "
                             f"the engine's trace {trace}" + ("" if replayed else f" {r.stdout[-300:]}{r.stderr[-300:]}"))
    return wrong, count


def formulas() -> list[str]:
    """The same list on every run."""
    pick = random.Random(SEED)
    state = ["fn(s: State) { s.hr == 1 }", "fn(s: State) { s.hr == 3 }", "State::np"]
    step = ["fn(s: State, t: State) { s.hr == t.hr }", "fn(s: State, t: State) { s.hr == 1 }",
            "fn(s: State, t: State) { t.hr == 1 }", "State::na"]

    def leaf(timed: bool, bound: bool) -> str:
        own = ["fn(s: State) { s.hr == n }", "fn(s: State, t: State) { t.hr == n }"] if bound else []
        return pick.choice(state + (step if timed or pick.random() < 0.05 else []) + own[:1 + timed])

    def formula(depth: int, timed: bool, bound: bool) -> str:
        if depth == 0 or pick.random() < 0.2:
            return leaf(timed, bound)
        op = pick.choice(["not", "always", "always", "eventually", "eventually", "implies", "implies", "and", "or",
                          "leads_to", "all", "exists"])
        if op == "not":
            return f"!({formula(depth - 1, timed, bound)})"
        if op in ("always", "eventually"):
            return f"{op}({formula(depth - 1, True, bound)})"
        if op == "leads_to":
            return f"leads_to({formula(depth - 1, True, bound)}, {formula(depth - 1, True, bound)})"
        if op in ("all", "exists"):
            if bound:
                return formula(depth - 1, timed, bound)
            return f"{op} n in 1..=2 {{ {formula(depth - 1, timed, True)} }}"
        sign = {"implies": "==>", "and": "&&", "or": "||"}[op]
        return f"({formula(depth - 1, timed, bound)}) {sign} ({formula(depth - 1, timed, bound)})"

    found: dict[str, None] = {}
    while len(found) < FORMULAS:
        f = formula(4, False, False)
        if "State, t: State" in f or "State::na" in f:
            found[f] = None
    return list(found)


def generated(chunk: list[str]) -> str:
    properties = "".join(f"    fn f{i}() -> Temporal {{\n        {f}\n    }}\n\n" for i, f in enumerate(chunk))
    listed = "".join(f"        State::f{i},\n" for i in range(len(chunk)))
    model = ("model {name} {{\n    init = State::init;\n    next = State::next;\n{fairness}"
             "    properties = [\n" + listed.replace("{", "{{") + "    ];\n}}\n")
    return ("struct State {\n    hr: 1..=3,\n}\n\nimpl State {\n"
            "    action init() -> State {\n        State { hr: 1 }\n    }\n\n"
            "    action next(self) -> State {\n        any { State { hr: self.hr % 3 + 1 }, State { hr: 1 } }\n    }\n\n"
            "    fn np() -> Temporal {\n        fn(s: State) { s.hr == 2 }\n    }\n\n"
            "    fn na() -> Temporal {\n        fn(s: State, t: State) { false }\n    }\n\n"
            f"{properties}}}\n\n" + model.format(name="loose", fairness="") + "\n"
            + model.format(name="fair", fairness="    fairness = [weakly_fair(State::next)];\n"))


def main() -> None:
    lane = Lane(sys.argv[1:5], families=sys.argv[6:] == ["families"])
    lane.library()
    d = lane.out / "compare"
    d.mkdir()
    wrong: list[str] = []
    count: Counter = Counter()

    certs = lane.out / "models"
    for row in models(lane, certs):
        if row[1] != "ok":
            print(*row, sep="\t")
            wrong.append(" ".join(row))
    for graph, model, cert, stutterless in lane.cases:
        if stutterless:
            continue
        # What the search did answer, which run.py holds to `want`.
        written = json.loads((certs / f"{cert}.cert.json").read_text())["properties"]
        said = {k: ("refuted" if "lasso" in v else "holds") for k, v in written.items()}
        more, seen = compare(lane, certs, f"{graph}.json", model, source(graph), said, certs / f"{cert}.cert.json",
                             f"{graph}_{model}")
        wrong += more
        count += seen
    controls, wrong_controls = dict(count), len(wrong)
    print(f"controls\t{controls}\t{wrong_controls} differences", flush=True)

    if lane.families:
        for message in wrong:
            print(message)
        rows = run["proofs"](lane, certs, "V11TwoFamilyControls", "F0.V11.FamilyControls")
        rows.append(("engine agreement", "FAILED" if wrong else "ok", str(controls)))
        # Exercise the same generated theorems as the corpus sweep, including both
        # the per-conjunct proof and the source-bound lasso case.
        for (graph, model, _, _), want in lane.cases.items():
            results = run["swept"](lane, d, GRAPHS[graph][0], model, siblings=True)
            checked = {k: r.removesuffix(", checked") for _, k, r in results if r.endswith(", checked")}
            ok = run["as_wanted"](checked, want)
            rows.append((f"generated: {model}", "ok" if ok else "FAILED", str(results)))
        run["report"](lane, rows)

    all_formulas = formulas()
    chunks = [all_formulas[i:i + CHUNK] for i in range(0, len(all_formulas), CHUNK)]

    def one(job: tuple[int, str]) -> tuple[list[str], Counter]:
        n, model = job
        here = d / f"g{n}_{model}"
        here.mkdir()
        text = generated(chunks[n])
        (here / "g.spock").write_text(text)
        graph = subprocess.run([lane.dump, "g.spock"], cwd=here, capture_output=True, check=True, timeout=120).stdout
        (here / "g.json").write_bytes(graph)
        said, lines = lane.search(here, "g.json", model, "c.cert.json", seconds=900)
        if not said:
            return [f"nothing judged in chunk {n} {model}: {lines[-3:]}"], Counter()
        more, seen = compare(lane, here, "g.json", model, text, said, here / "c.cert.json", f"g{n}_{model}")
        _, _, names = block(text, model)
        for k, x in enumerate(more):
            found = re.search(r"State::f(\d+)\b", x)
            if found:
                more[k] = f"{x}\n      {chunks[n][int(found[1])]}"
        seen["left open by the reader"] += len(names) - len(said)
        return more, seen

    with ThreadPoolExecutor(limited(4)) as pool:
        for more, seen in pool.map(one, [(n, m) for n in range(len(chunks)) for m in ("loose", "fair")]):
            wrong += more
            count += seen
    print(f"generated\t{dict(count - Counter(controls))}\t{len(wrong) - wrong_controls} differences")
    (lane.out / "differences.txt").write_text("\n".join(wrong) + "\n")
    for x in wrong[:30]:
        print(x)
    print(f"{len(wrong)} differences from the engine")
    raise SystemExit(bool(wrong))


if __name__ == "__main__":
    main()

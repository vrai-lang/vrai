"""Negative controls: every v1.1 rule, certificate field and audit check, broken in turn.

    python3 -B controls.py BUILD OUT LEAN DUMP

OUT must not exist yet. A source control changes one place in a model that the same run proves
or loads unchanged. It passes only if the search writes no certificate and the kernel proves
that the changed source has no verdict. A certificate control changes a certificate that the
same run accepts, and passes only if the kernel proves that the check returns false, or if Lean
rejects the file with the expected message.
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

from prove import HEADER, ROOT

HERE = Path(__file__).resolve().parent
VALID = HERE / "controls/valid.spock"
TYPES = HERE / "controls/types.spock"
CONSTANT = HERE / "controls/constant.spock"
SHARED = HERE / "controls/shared.spock"
CONTROLS = HERE / "controls"
SPECS = ROOT / "spock/specs"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])

# Name, source, model, text to replace, replacement, reason the reader must give.
SOURCES = [
    ("grouped match, one alternative missing", VALID, "grouped",
     "Idle | Ready | Done(_) => true", "Idle | Done(_) => true", "match is not exhaustive"),
    ("alternatives bind different names", VALID, "grouped",
     "Held { owner, left: _ } | Done(owner)", "Held { owner, left: _ } | Done(who)",
     "alternatives bind different names"),
    ("alternatives bind different types", VALID, "grouped",
     "Held { owner, left: _ } | Done(owner)", "Held { left: owner, owner: _ } | Done(owner)",
     "alternatives bind different names"),
    ("alternative from another type", VALID, "grouped",
     "Idle | Ready | Done(_) => true", "Idle | Ready | Done(_) | None => true",
     "unknown constructor"),
    ("pattern names an unknown payload field", VALID, "grouped",
     "Held { owner, left } =>", "Held { owner, right } =>", "unknown payload field"),
    ("pattern omits a payload field", VALID, "grouped",
     "Held { owner, left } =>", "Held { owner } =>", "missing payload field"),
    ("pattern repeats a payload field", VALID, "grouped",
     "Held { owner, left: _ } |", "Held { owner, left: _, left: _ } |", "repeated payload field"),
    ("pattern has the wrong constructor", VALID, "grouped",
     "Held { owner, left } =>", "Kept { owner, left } =>", "unknown constructor"),
    ("positional pattern on a named payload", VALID, "grouped",
     "Held { owner, left } =>", "Held(owner, left) =>", "payload shape"),
    ("constructor value with an unknown field", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: k, right: 2 }", "unknown field"),
    ("constructor value without a field", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: k }", "missing field"),
    ("constructor value with a wrong type", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: 1, left: 2 }", "type mismatch"),
    ("require let that always matches", VALID, "guarded",
     "require let Done(k) = self.task; Self { ..self, task: Idle, seen: self.seen | {k} }",
     "require let k = self.task; Self { ..self, task: Idle }", "this pattern guards nothing"),
    ("require let with a wrong arity", VALID, "guarded",
     "require let Done(k)", "require let Done(k, _)", "pattern arity"),
    ("comprehension condition is not a Bool", VALID, "subsets",
     "if !(k in self.seen)", "if self.seen", "type mismatch"),
    ("comprehension element of a wrong type", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ 1 for k: Key if !(k in self.seen) }", "type mismatch"),
    ("comprehension over an integer", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k in 3 if !(k in self.seen) }", "binder domain"),
    ("comprehension over an infinite type", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k: Int if k > 0 }", "binder type"),
    ("comprehension over a sequence", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k in self.log }", "sequence domain"),
    ("set binder past the budget", VALID, "subsets",
     "type Key = {a, b, c};\n    init = State::init;\n    next = State::subsets;\n    invariants = [State::ok];",
     "type Key = {a, b, c, d, e, f, g, h, i, j, k, l, m};\n    init = State::init;\n"
     "    next = State::subsets;\n    invariants = [State::ok];", "binder budget"),
    ("unknown method", VALID, "methods", "self.log.push(k)", "self.log.shove(k)", "method"),
    ("method of another collection", VALID, "methods", "self.log.push(k)", "self.seen.push(k)", "method"),
    ("method argument of a wrong type", VALID, "methods", "self.log.push(k)", "self.log.push(1)", "element type"),
    ("method argument missing", VALID, "methods", "self.count.update(k, self.count[k] + 1)",
     "self.count.update(k)", "method"),
    ("method on the wrong receiver", VALID, "methods", "self.total() < 2", "self.log.total() < 2", "method"),
    ("one_of over a scalar", VALID, "chosen", "one_of(self.fresh())", "one_of(self.total())", "one_of"),
    ("unknown name", VALID, "chosen", "let k = one_of(self.fresh());", "let kk = one_of(self.fresh());", "k"),
    ("two functions of one name", VALID, "chosen", "fn quiet(t: Task) -> Bool {",
     "fn owner(t: Task) -> Bool {", "ambiguous declaration"),
    ("question mark inside an expression", VALID, "early",
     "let k = holder(t)?;\n    Ok({k})", "Ok({holder(t)?})", "expression"),
    ("question mark on another error type", VALID, "early",
     "fn holders(t: Task) -> Result<Set<Key>, Int>", "fn holders(t: Task) -> Result<Set<Key>, Bool>",
     "pattern type"),
    ("match on a Result without Err", VALID, "early",
     "let k = holder(t)?;\n    Ok({k})", "match holder(t) { Ok(k) => Ok({k}) }", "match is not exhaustive"),
    ("a function with a built-in name", VALID, "chosen", "fn quiet(t: Task) -> Bool {",
     "fn one_of(t: Task) -> Bool {", "reserved name"),
    ("a set of structs that hold a rational", TYPES, "elements", "struct Box { r: Int }",
     "struct Box { r: Rational }", "rational element"),
    ("a set of structs that hold a rational deeper", TYPES, "elements", "struct Crate { box: Box }",
     "struct Crate { box: Frac }", "rational element"),
    ("a table keyed by a variant that holds a rational", TYPES, "elements", "Low(Int)",
     "Low(Rational)", "rational element"),
    ("a set literal of rational structs", TYPES, "literals", "[Frac { r: Rational::new(1, 2) }]",
     "{Frac { r: Rational::new(1, 2) }}", "rational element"),
    ("a table literal with rational keys", TYPES, "literals",
     "{ 1 -> Frac { r: Rational::new(1, 2) } }", "{ Frac { r: Rational::new(1, 2) } -> 1 }",
     "rational element"),
    ("one_of annotated with another type", TYPES, "choice", "let x: Int = one_of({1, 2});",
     "let x: Bool = one_of({1, 2});", "type mismatch"),
    ("one_of annotated with a width", TYPES, "choice", "let x: Int = one_of({1, 2});",
     "let x: u8 = one_of({self.i});", "type mismatch"),
    ("alternatives bind Nat and Int", TYPES, "grouped_types", "Right(Nat)", "Right(Int)",
     "alternatives bind different names"),
    ("init returns another type", TYPES, "elements", "model elements { init = State::init;",
     "model elements { init = State::zero;", "state type"),
    ("next returns another type", TYPES, "elements", "model elements { init = State::init; next = State::still;",
     "model elements { init = State::init; next = State::count;", "state type"),
    ("the state is not a struct", TYPES, "elements", "model elements { init = State::init; next = State::still; invariants = [State::ok]; }",
     "model elements { init = Phase::begin; next = Phase::turn; invariants = []; }", "state type"),
    ("an action returns an Int as a Nat", TYPES, "results", "action again() -> Int",
     "action again() -> Nat", "action type"),
    ("an action result is annotated as a Nat", TYPES, "results", "let x = State::again();",
     "let x: Nat = State::again();", "action type"),
    ("a constant with the name of an imported constructor", CONSTANT, "shared",
     "self.other == labels::Pc::Cs", "self.other == Cs", "modules: ambiguous name Cs"),
    ("a shared constructor compared with a method result", SHARED, "untracked",
     "self.get() != labels::Pc::Out", "self.get() != Cs", "modules: ambiguous constructor Cs"),
    ("a shared constructor compared with a call", SHARED, "untracked",
     "copy(self.other) != labels::Pc::Out", "copy(self.other) != Cs",
     "modules: ambiguous constructor Cs"),
    ("barriers: one grouped pc missing", SPECS / "barriers.spock", "six",
     "A6 | A7 | A8 | A9 | A10 => B1", "A6 | A8 | A9 | A10 => B1", "match is not exhaustive"),
    ("barriers: last group missing", SPECS / "barriers.spock", "six",
     "A11 | A12 => if self.gate_2 > 0 { B0 } else { B1 },", "", "match is not exhaustive"),
    ("barriers: a pc of the abstract barrier in a group", SPECS / "barriers.spock", "six",
     "A6 | A7 | A8 | A9 | A10 => B1", "A6 | B1 | A7 | A8 | A9 | A10 => B1", "modules: unresolved name B1"),
    ("lock_hs: wrong payload field", SPECS / "lock_hs.spock", "two_procs",
     "Stuttering { ctxt, val } => {\n                require", "Stuttering { ctxt, value } => {\n                require",
     "modules: unknown pattern field"),
    ("lock_hs: wrong constructor", SPECS / "lock_hs.spock", "two_procs",
     "Stuttering { ctxt, val } => {\n                require", "Top { ctxt, val } => {\n                require",
     "modules: unknown pattern field"),
]

# Models that must give no verdict, or whose failure must be reported and not missed.
RUNS = [("runtime", "runaway", "gap", "fuel"), ("runtime", "wide", "gap", "set budget"),
        *(("runtime", m, "violation", ["step"])
          for m in ("overflow", "divides", "past_end", "no_key", "guard_fault")),
        ("runtime", "leaves_range", "violation", ["false", 0]),
        *(("probes", m, "violation", ["fault", 0]) for m in ("in1", "ck", "rem1")),
        ("names", "shadow_safe", "violation", ["false", 0]),
        ("names", "shadow_match", "violation", ["false", 0]),
        ("widths", "w15", "violation", ["fault", 0]),
        ("bounds", "natural", "violation", ["step"])]


def line(out: str, message: str) -> str:
    """The line of Lean's output that carries the message, or its first line."""
    lines = out.splitlines() or ["no output"]
    return next((x for x in lines if message in x), lines[0])[-140:]


def safe_name(text: str) -> str:
    return re.sub(r"\W+", "_", text)


def lean(d: Path, name: str, text: str, seconds: int = 120) -> tuple[int, str]:
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M6000", "-s262144", "-DwarningAsError=true", "-o",
                        f"{name}.olean", f"{name}.lean"], cwd=d, capture_output=True, text=True,
                       timeout=seconds, env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def graph(d: Path, source: Path, text: str) -> None:
    """Export a source with the files it uses beside it."""
    src = d / "src/spock/specs"
    src.mkdir(parents=True)
    for path in [CONTROLS / "labels.spock"] if source.parent == CONTROLS else SPECS.glob("*.spock"):
        shutil.copy(path, src)
    (src / source.name).write_text(text)
    data = subprocess.run([DUMP, f"spock/specs/{source.name}"], cwd=d / "src",
                          capture_output=True, check=True, timeout=30).stdout
    (d / "graph.json").write_bytes(data)


def search(d: Path, model: str) -> str:
    (d / "Run.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    r = subprocess.run([LEAN, "-j1", "--run", "Run.lean", "graph.json", model, "300"], cwd=d,
                       capture_output=True, text=True, timeout=100,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    (d / "search.log").write_text(r.stdout + r.stderr)
    return r.stdout.strip()


def data(model: str) -> str:
    return f"""import V11Cert
import V11Refuse
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def audit(d: Path, root: str, module: str = "Control") -> bool:
    code, text = lean(d, f"{module}Audit", f"import {module}\nimport V11Audit\n"
                      f'#eval auditRoot ``{root} [``F0.V11.read] "{root}"\n')
    return code == 0 and "legacy 0/0, search 0/0" in text


def source_control(spec: tuple) -> tuple[str, str, str]:
    name, source, model, old, new, why = spec
    d = OUT / safe_name(name)
    text = source.read_text()
    if text.count(old) != 1:
        return name, "BROKEN", f"{text.count(old)} matches"
    graph(d, source, text.replace(old, new))
    found = search(d, model)
    if not found.startswith("refused") or (d / "cert.json").exists():
        return name, "FAILED", found
    code, out = lean(d, "Control", data(model) + f"""
theorem refused : refusedFor graph model {json.dumps(why)} = true := kernel_rfl%
theorem silent : Silent graph model := silent_of_refused refused
""")
    if code:
        return name, "FAILED", f"{found} (expected {why})"
    return name, "ok" if audit(d, "silent") else "FAILED", found.split("\t")[1]


def base(source: Path, model: str) -> tuple[str, str, str]:
    """The unchanged model: proved here if small, loaded otherwise."""
    name = f"unchanged {source.stem}::{model}"
    d = OUT / safe_name(name)
    graph(d, source, source.read_text())
    found = search(d, model)
    kind = found.splitlines()[-1].split("\t")[0]
    scope = "scope" if source == VALID else "program.scope"
    text = data(model) + f'def program : Program := program% "graph.json" "{model}"\n'
    text += "theorem bound : Bound graph model program.scope program := ⟨kernel_rfl%, rfl⟩\n"
    if kind == "safe":
        text += ('def t : Tree := tree% "cert.json"\n'
                 "theorem root : Safe graph model program.scope := safe bound kernel_rfl% "
                 "(kernel_rfl% : clean program t t = true)\n")
    elif kind == "violation":
        text += ('theorem root : Violation graph model program.scope (trace% "cert.json") '
                 '(failure% "cert.json") := violation bound kernel_rfl%\n')
    else:
        text += "theorem root : ∃ p, Bound graph model program.scope p := ⟨program, bound⟩\n"
    code, _ = lean(d, "Control", text)
    good = code == 0 and audit(d, "root")
    return name, "ok" if good else "FAILED", kind


def runtime_control(spec: tuple) -> tuple[str, str, str]:
    """A model that loads, and whose start is a gap or whose run meets a fault."""
    file, model, kind, detail = spec
    name = f"{file}: {model}"
    source = CONTROLS / f"{file}.spock"
    d = OUT / safe_name(name)
    graph(d, source, source.read_text())
    found = search(d, model).splitlines()[-1].split("\t")
    text = data(model) + f'def program : Program := program% "graph.json" "{model}"\n'
    if kind == "gap":
        if found != ["gap", detail] or (d / "cert.json").exists():
            return name, "FAILED", " ".join(found)
        text += "theorem root : Silent graph model := silent_of_stuck (p := program) kernel_rfl% kernel_rfl%\n"
    else:
        failure = json.loads((d / "cert.json").read_text())["failure"] if found[0] == kind else None
        if failure != detail:
            return name, "FAILED", f"{found} {failure}"
        text += """theorem bound : Bound graph model program.scope program := ⟨kernel_rfl%, rfl⟩
theorem root : Violation graph model program.scope (trace% "cert.json") (failure% "cert.json") :=
  violation bound kernel_rfl%
"""
    code, out = lean(d, "Control", text)
    good = code == 0 and audit(d, "root")
    return name, "ok" if good else "FAILED", " ".join(found[:2]) if good else out[:200]


# Certificate controls. Each is a statement about the accepted certificate of `guarded`, or a
# file that Lean must reject with the text given.
PROVED = [
    ("a state is missing", "theorem root : (program.starts.all short.has && clean program short short) = false"),
    ("a state is changed", "theorem root : (program.starts.all odd.has && clean program odd odd) = false"),
    ("states are out of order", "theorem root : (program.starts.all bent.has && clean program bent bent) = false"),
    ("the start state is missing", "theorem root : program.starts.all rootless.has = false"),
    ("an empty state set", "theorem root : program.starts.all Tree.leaf.has = false"),
    ("a v1.0 state is missing", "theorem root : agreeOn graph model program oldShort oldShort = false"),
]
TRACE = [
    ("the trace skips a state", "theorem root : broken program [last] failure = false"),
    ("the trace stops early", "theorem root : broken program first failure = false"),
    ("the trace reports another failure", "theorem root : broken program trace .deadlock = false"),
    ("the trace reports another slot", "theorem root : broken program trace (.predicateFalse 0) = false"),
    ("an empty trace", "theorem root : broken program [] failure = false"),
]
REJECTED = [
    ("a certificate of another policy", '"policy":"canonical-v11/1"', '"policy":"canonical-finite/1"',
     "certificate policy canonical-finite/1"),
    ("a certificate without a policy", '"policy":"canonical-v11/1",', "", "String expected"),
]


def certificates() -> list[tuple[str, str, str]]:
    results = []
    d = OUT / "certificate_base"
    graph(d, VALID, VALID.read_text())
    if "safe" not in search(d, "guarded"):
        return [("certificate base", "FAILED", "no certificate")]
    cert = json.loads((d / "cert.json").read_text())
    old = json.loads((d / "old.json").read_text()) if (d / "old.json").exists() else None
    states = cert["states"]
    start = next(i for i, v in enumerate(states) if v["a"][0]["k"] == 0 and v["a"][1] == [])

    def write(name: str, vs: list) -> None:
        (d / name).write_text(json.dumps(cert | {"states": vs}))

    gone = 5 if start != 5 else 6
    changed = json.loads(json.dumps(states))
    changed[gone]["a"][1] = [{"k": 7, "a": []}]
    write("short.json", states[:gone] + states[gone + 1:])
    write("odd.json", changed)
    write("bent.json", [states[-1], *states[1:-1], states[0]])
    write("rootless.json", states[:start] + states[start + 1:])
    head = data("guarded") + 'def program : Program := program% "graph.json" "guarded"\n'
    head += "".join(f'def {n} : Tree := tree% "{n}.json"\n' for n in ("short", "odd", "bent", "rootless"))
    jobs = []
    for i, (name, statement) in enumerate(PROVED):
        if "oldShort" in statement:
            continue
        jobs.append((name, d, f"Proved{i}", head + statement + " := kernel_rfl%\n"))
    # The scope and the graph are part of the claim.
    jobs.append(("a claim of another scope", d, "Scope", head + """
theorem root : ¬ Safe graph model (.projected [("symmetry", 9)] []) :=
  (wrong_scope (p := program) kernel_rfl% (by decide)).1
"""))
    t = OUT / "trace_base"
    graph(t, VALID, VALID.read_text())
    if "violation" not in search(t, "subsets_seen"):
        return [("trace base", "FAILED", "no trace")]
    trace_head = data("subsets_seen") + """def program : Program := program% "graph.json" "subsets_seen"
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
def last : V := trace.head!
def first : List V := trace.tail
"""
    for i, (name, statement) in enumerate(TRACE):
        jobs.append((name, t, f"Trace{i}", trace_head + statement + " := kernel_rfl%\n"))
    # Agreement, on a v1.0 model of the corpus.
    a = OUT / "agreement_base"
    die = SPECS / "die_hard.spock"
    graph(a, die, die.read_text())
    search(a, "die_hard")
    olds = json.loads((a / "old.json").read_text())
    (a / "oldShort.json").write_text(json.dumps(olds[:3] + olds[4:]))
    jobs.append(("a v1.0 state is missing", a, "Old", data("die_hard") + """
def program : Program := program% "graph.json" "die_hard"
def oldShort : Old := old% "oldShort.json"
""" + PROVED[-1][1] + " := kernel_rfl%\n"))

    def run(job: tuple) -> tuple[str, str, str]:
        name, where, module, text = job
        code, out = lean(where, module, text)
        good = code == 0 and audit_checked(where, module)
        return name, "ok" if good else "FAILED", "check is false" if good else out[:200]

    def audit_checked(where: Path, module: str) -> bool:
        code, out = lean(where, f"{module}Audit", f"import {module}\nimport V11Audit\n"
                         f'#eval auditRoot ``root [] "{module}"\n')
        return code == 0 and "legacy 0/0, search 0/0" in out

    with ThreadPoolExecutor(3) as pool:
        results += pool.map(run, jobs)
    text = (d / "cert.json").read_text()
    for i, (name, a_, b_, message) in enumerate(REJECTED):
        if text.count(a_) != 1:
            results.append((name, "BROKEN", a_))
            continue
        (d / f"rejected{i}.json").write_text(text.replace(a_, b_))
        code, out = lean(d, f"Rejected{i}", head + f'def t : Tree := tree% "rejected{i}.json"\n')
        results.append((name, "ok" if code and message in out else "FAILED", line(out, message)))
    # A program literal does not fit another graph, nor a tampered state set a proof.
    kernel = [("the program of another model", d, 'theorem root : read graph "chosen" = .ok program := kernel_rfl%\n'),
              ("a proof over a changed state set", d,
               "theorem root : clean program short short = true := kernel_rfl%\n")]
    for i, (name, where, statement) in enumerate(kernel):
        code, out = lean(where, f"Kernel{i}", head + statement)
        results.append((name, "ok" if code and "(kernel)" in out else "FAILED", "kernel type mismatch"))
    audits = [
        ("audit: sorry", "theorem root : 1 = 1 := by sorry", "", "unexpected axiom sorryAx", False),
        ("audit: compiled evaluation", "theorem root : 2 + 2 = 4 := by native_decide", "", "unexpected axiom", True),
        ("audit: search import", "import V11Search\ntheorem root : 1 = 1 := rfl", "", "search or second reader", True),
        ("audit: second reader",
         "import Canonical\ntheorem root : SourceSem.load = SourceSem.load := rfl", "",
         "search or second reader", True),
        ("audit: unused reader", "theorem root : 1 = 1 := rfl", "``F0.V11.read", "does not use", True)]
    e = OUT / "audit_base"
    e.mkdir()
    for i, (name, text, needs, message, strict) in enumerate(audits):
        body = text if text.startswith("import") else "import V11Agree\n" + text
        (e / f"A{i}.lean").write_text(body + "\n")
        flags = [] if not strict else ["-DwarningAsError=true"]
        subprocess.run([LEAN, "-j1", *flags, "-o", f"A{i}.olean", f"A{i}.lean"], cwd=e, check=True,
                       capture_output=True, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
        code, out = lean(e, f"A{i}Audit", f"import A{i}\nimport V11Audit\n"
                         f'#eval auditRoot ``root [{needs}] "A{i}"\n')
        results.append((name, "ok" if code and message in out else "FAILED", line(out, message)))
    return results


def main() -> None:
    OUT.mkdir()
    models = sorted({(s, m) for _, s, m, *_ in SOURCES} | {(VALID, "subsets_seen")})
    with ThreadPoolExecutor(7) as pool:
        certificate = pool.submit(certificates)
        bases = [pool.submit(base, s, m) for s, m in models]
        sources = [pool.submit(source_control, s) for s in SOURCES]
        runs = [pool.submit(runtime_control, s) for s in RUNS]
        rows = [f.result() for f in bases + sources + runs] + certificate.result()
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

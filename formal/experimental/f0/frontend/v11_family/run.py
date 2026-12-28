"""Prove models safe for every number of elements of one type, and check that changed models are refused.

    python3 -B run.py BUILD OUT LEAN DUMP [FILE::MODEL TYPE=1.. | FILE::MODEL CONSTANT=LOW..HIGH]

BUILD holds the library that `just build` makes, and OUT must not exist yet. A request names a source, a model, and what varies with its
domain. A type varies in the number of its atoms, and the domain is every number from 1 up. A constant varies in its value, and the domain has
two ends, because the reader has a limit there. Such a claim is about the numbers of the domain and no others, and it is printed with its
ends and listed apart. Nothing else about a model is given to Lean, and the source is not changed. The two methods are tried in turn for
a type, and the first of them for a constant. A request ends as `safe`, with the method and its size, or as `open`, with the reason of each.

Without a request, every row of targets.tsv runs, and then the controls. Its other columns say what must come out: the method that
proves the model, or `read` if only the reader's part is proved, and whether the claim covers deadlock, the settings that the
claim names as not covered, with their places, the place and the names of the step properties, and `counts`: `every` for a claim about every
number, and `admitted` for one about all admitted counts, which is listed apart and is in no other total. The source is the pinned one of the census. If it has
a `base`, then an author wrote more clauses into a copy of that pinned source, and such a proof is no automatic one.

OUT/cost.tsv has the CPU seconds and the peak memory of each Lean process. A target over LIMIT fails.
"""
import csv
import hashlib
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND, ROOT = HERE.parent, HERE.parents[4]
MODULES = ("WideAbstract FamilyStatementV11 FamilyReader FamilyLoad FamilyEval FamilyBridge FamilyRead FamilyShape FamilyBounds FamilyExpr "
           "FamilyRows FamilySeen FamilyAvailable FamilyWindow FamilyReturns FamilyAct FamilyIdle FamilyWrites FamilyCover FamilyPoint FamilySafe FamilyCells FamilyGuards FamilyCarry FamilyBranches FamilyCellSteps FamilyProve FamilyBreak FamilyKind FamilyForm FamilyPath FamilyClose FamilyInduct "
           "FamilyControls FamilySet FamilySymbolic NumberStatementV11 CountStatementV11 CountReader CountEval CountRead CountBreak V11BehaviorAgree CountInduct "
           "CountSymbolic").split()
HOMES = {"NumberStatementV11": "v11_number", "V11BehaviorAgree": "v11"}  # of the modules that are not here
METHODS = {"symbolic-preservation": "family_symbolic", "cutoff-enumeration": "family_safe"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
READ, SAFE = "varies described reads today claimed".split(), "safe every source".split()
# The heartbeat limit is Lean's default.
HEADER = "import FamilySymbolic\nimport FamilyBreak\nset_option maxRecDepth 65536\nopen F0.V11 F0.V11.Family\n"
COUNT = "import CountSymbolic\nimport CountBreak\nset_option maxRecDepth 65536\nopen F0.V11 F0.V11.Count\n"  # for a constant, in the same way
LIMIT = (600, 8000)  # CPU seconds and MB for a target
COMMIT = ("spock/specs/tcommit.spock", "three_rms", "RM")
GUARD = " && self.can_commit()"
VOTES = " && all rm: RM { rm in self.tm_prepared }"
CHECKED = "                    require self.tm_state == Commit;\n"
STOP = "            self.terminating(),\n"
# The clauses that an author wrote for two_phase_btm, and what is no longer proved without each.
STUCK = "a state without a step"
CLAUSES = {
    "committing": "consistency does not hold after a step", "committed": "committing does not hold after a step",
    "aborting": "consistency does not hold after a step", "undecided": "taken_over does not hold after a step",
    "taken_over": "undecided does not hold after a step", "finished": STUCK, "waits": STUCK,
}
# A constant that varies: the model of the controls, its constant and every number that the reader takes for it.
BARRIER = ("spock/specs/barrier.spock", "six", "N", "1 16777216")
MOST = 1 << 24  # the values of a range that the reader takes
COUNTED = "owned once reads described claimed safe every".split()  # and `today source` if the number of the source is in the domain
BROKEN = "barrier_property does not hold of a step"
ARRIVES, OPENS = "require self.pc[p] == B0;", "        require all p: Proc { self.pc[p] == B1 };\n"
# Changed copies that fail at the number of the source: how, and why there is no proof.
FAILING = {
    "blocked": (ARRIVES, "require self.pc[p] == B0 && exists q: Proc { q != p && self.pc[q] == B0 };", "deadlock", STUCK),
    "shut": ("            self.b1(),\n", "", "deadlock", STUCK),
    "unguarded": (OPENS, "", "stepPropertyFalse 0", BROKEN),
    "backwards": ("==> next.pc[q] == B1", "==> next.pc[q] == B0", "stepPropertyFalse 0", BROKEN),
    "beyond": ("==> next.pc[q] == B1", "==> (next.pc[q + 1] == B1 || next.pc[q + 1] == B0)", "stepPropertyFault 0", "barrier_property may have a fault"),
}
FIELD, LEAVES = "    pc: Map<Proc, Pc>,\n", "        State { pc: { p -> B0 for p: Proc } }\n    }\n\n    action next"
STARTS = "        State { pc: { p -> B0 for p: Proc } }\n    }\n\n    action b0"
KEEPS = LEAVES.replace("State { pc", "Self { ..self, pc")
LISTED, SAYS = "    step_properties = [State::barrier_property];", "    // No process leaves"
KNOWN = "    fn known(self) -> Bool {\n        all p: Proc { %s }\n    }\n\n" + SAYS


def beside(field: str, start: str, declared: str = "") -> list[tuple[str, str]]:
    """Barrier with one more field in its state, which no step changes."""
    return [(FIELD, f"{FIELD}    {field},\n"), (STARTS, STARTS.replace(" } }", f" }}, {start} }}", 1)), (LEAVES, KEEPS),
            ("type Proc = 1..=N;", f"type Proc = 1..=N;{declared}")]


# Copies that are read and that the method does not cover, with the reason and the domain if it is another.
UNCOVERED = {
    "short": (beside("late: Map<Late, Pc>", "late: { p -> B0 for p: Late }", "\n\ntype Late = 1..=3;"), "a map from another range", None),
    "late": (beside("late: Map<Late, Pc>", "late: { p -> B0 for p: Late }", "\n\ntype Late = 2..=N;"), "depends on N beside its N elements", "3 16777216"),
    "number": (beside("last: 0..=9", "last: 0"), "a number that is no element", None),
    "after": ([(ARRIVES, "require self.pc[p] == B0 && p + 1 > 0;")], "an expression of the model has no kind here", None),
    "order": ([(ARRIVES, "require self.pc[p] == B0 && all q: Proc { q < p ==> self.pc[q] == B1 };")],
              "an expression of the model has no kind here", None),
    "first": ([(ARRIVES, "require self.pc[p] == B0 && self.pc[1] == B0;")], "an expression of the model has no kind here", None),
    "wrong": ([(LISTED, f"{LISTED}\n    invariants = [State::known];"), (SAYS, KNOWN % "self.pc[p] == B0")],
              "known does not hold after a step", None),
    "claimed": ([(LISTED, f"{LISTED}\n    inductive = [State::known];"), (SAYS, KNOWN % "self.pc[p] == B0")],
                "a list called inductive is not covered here", None),
}
# Copies that are safe: a step to the same state is a step, the elements may start at 0, and an invariant may be declared.
COVERED = {
    "idle": [("self.pc.update(p, B1)", "self.pc.update(p, B0)")],
    "zero": [("type Proc = 1..=N;", "type Proc = 0..N;")],
    "known": [(LISTED, f"{LISTED}\n    invariants = [State::known];"), (SAYS, KNOWN % "self.pc[p] == B0 || self.pc[p] == B1")],
}
# The range check decides on the table of types, and the kind of a map of the elements fits no other range.
RANGES = '''open Family (Kd) in
example : fits [[[.map everyNumber .never]]] 64 (.data 0) (.struct [.map (.enum 2)]) = true ∧
    fits [[[.map (.range 1 3) .never]]] 64 (.data 0) (.struct [.map (.enum 2)]) = false ∧
    fits [[[.map (.range 2 97) .never]]] 64 (.data 0) (.struct [.map (.enum 2)]) = false ∧
    fits [[[.range 0 9]]] 64 (.data 0) (.struct [.name]) = false ∧
    fits [[[.range 0 9]]] 64 (.data 0) (.struct [.enum 10]) = false ∧
    fits [[[everyNumber]]] 64 (.data 0) (.struct [.bool]) = false := by decide
'''
# A certificate closes its own goal and no other, and the one for the changed action does not close the goal of the changed source.
CERTIFICATES = '''open Lean Meta in
run_meta do
  let load (path : String) : MetaM Asked := do
    let g ← graphAt path
    let (n, parts) ← markedParts g "three_rms" "RM"
    let (shape, state) ← stateShape (← layoutOf parts "RM")
    taskOf g "three_rms" "RM" n parts shape state
  let (whole, broken) := (← load "tcommit.json", ← load "broken.json")
  let certs ← whole.prove "three_rms" "RM"
  let closes (t : Asked) (g : Goal) (c : Cert) : MetaM Bool := do
    match Kernel.whnf (← getEnv) {} (← mkAppM ``Goal.closes #[toExpr t.script.S, toExpr g, toExpr c]) with
    | .ok e => if e.isConstOf ``true then pure true else if e.isConstOf ``false then pure false else throwError "no value"
    | .error _ => throwError "no value"
  for (g, i) in whole.goals.zipIdx do for (c, j) in certs.zipIdx do
    unless (← closes whole g c) == (i == j) do throwError "certificate {j} for goal {i}"
  let left ← (broken.goals.zip certs).mapM fun (g, c) => closes broken g c
  unless broken.goals.length == certs.length && left.count false == 1 do throwError "the certificates of another source: {left}"
'''
# The same for the goals of a constant, and for the goal about the step that the changed copy lets through.
COUNT_CERTIFICATES = '''open Lean Meta in
run_meta do
  let load (path : String) : MetaM Family.Asked := do pure (← wantedOf (← Family.graphAt path) "six" "six" "N").asked
  let (whole, broken) := (← load "barrier.json", ← load "unguarded.json")
  let certs ← whole.prove "six" "N"
  let closes (t : Family.Asked) (g : Family.Goal) (c : Family.Cert) : MetaM Bool := do
    match Kernel.whnf (← getEnv) {} (← mkAppM ``Family.Goal.closes #[toExpr t.script.S, toExpr g, toExpr c]) with
    | .ok e => if e.isConstOf ``true then pure true else if e.isConstOf ``false then pure false else throwError "no value"
    | .error _ => throwError "no value"
  for (g, i) in whole.goals.zipIdx do for (c, j) in certs.zipIdx do
    unless (← closes whole g c) == (i == j) do throwError "certificate {j} for goal {i}"
  let left ← (broken.goals.zip certs).mapM fun (g, c) => closes broken g c
  unless broken.goals.length == certs.length && left.contains false do throwError "the certificates of another source: {left}"
'''


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


@dataclass(frozen=True)
class Request:
    source: Path  # from the root of the repository, or absolute
    model: str
    kind: str  # a type, or a constant
    low: int
    high: int | None  # none for a type

    @classmethod
    def read(cls, target: str, domain: str) -> "Request":
        source, _, model = target.rpartition("::")
        found = re.fullmatch(r"(\w+)=(\d+)\.\.(\d*)", domain)
        need(bool(source and re.fullmatch(r"\w+", model)) and found is not None, "a request is FILE::MODEL TYPE=1.. or CONSTANT=LOW..HIGH")
        low, high = int(found[2]), int(found[3]) if found[3] else None
        need(high is not None or low == 1, f"{domain}: a type of atoms has every number from 1 up, and a constant needs both ends")
        need(high is None or 1 <= low <= high, f"{domain}: a proof here is about positive numbers, and there must be one")
        return cls(Path(source), model, found[1], low, high)

    @property
    def domain(self) -> str:
        return f"{self.kind}={self.low}..{'' if self.high is None else self.high}"


@dataclass(frozen=True)
class Said:
    """What a claim about a constant says beside its domain. `steps` has the place of the step properties and their names."""
    deadlock: str
    scope: str
    steps: str
    source: bool  # is the number of the source in the domain?

    @classmethod
    def read(cls, name: str, log: str) -> "Said":
        """From the answer to `#check @NAME.claimed`."""
        claim = log.partition("CountClaim")[2]
        deadlock = re.search(r"(true|false)\s*$", claim)
        need(deadlock is not None, f"{name}: another claim\n{log[:2000]}")
        steps = re.search(r"position := (\d+),\s*names := \[(.*?)\]", claim, re.S)
        return cls(deadlock[1], scope_of(claim), " ".join([steps[1], *re.findall(r'"(\w+)"', steps[2])]) if steps else "-",
                   re.search(r"with \d+ in the source", log) is not None)


@dataclass
class Ran:
    code: int
    log: str
    cpu: float
    peak: float  # MB


class Family:
    def __init__(self, build: Path, out: Path, lean: Path, dump: Path) -> None:
        self.build, self.out, self.lean, self.dump = build, out, lean, dump
        out.mkdir(parents=True)
        self.lib = out / "lib"
        self.lib.mkdir()

    def compile(self, name: str, text: str, olean: bool = False) -> Ran:
        """One Lean process, with what it cost."""
        (self.out / f"{name}.lean").write_text(text)
        env = dict(os.environ, LEAN_PATH=f"{self.build / 'lib'}:{self.lib}")
        extra = ["-o", self.lib / f"{name}.olean"] if olean else []
        path = self.out / f"{name}.log"
        with path.open("wb") as log:
            run = subprocess.Popen([self.lean, "-j2", "-s65536", f"-M{LIMIT[1]}", "-DwarningAsError=true", *extra, f"{name}.lean"],
                                   cwd=self.out, env=env, stdout=log, stderr=subprocess.STDOUT)
            _, status, used = os.wait4(run.pid, 0)
        run.returncode = os.waitstatus_to_exitcode(status)
        peak = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
        ran = Ran(run.returncode, path.read_text(), used.ru_utime + used.ru_stime, peak)
        with (self.out / "cost.tsv").open("a") as f:
            f.write(f"{name}\t{ran.code}\t{ran.cpu:.1f}\t{ran.peak:.0f}\n")
        return ran

    def graph(self, name: str, source: Path) -> Path:
        path = self.out / f"{name}.json"
        path.write_bytes(subprocess.check_output([self.dump, source], cwd=ROOT, timeout=60))
        return path

    def read(self, name: str, model: str, kind: str) -> str:
        return f'family_read {name} "{name}.json" "{model}" "{kind}"\n'

    def safe(self, name: str, model: str, kind: str, method: str = "cutoff-enumeration") -> str:
        return self.read(name, model, kind) + f'{METHODS[method]} {name} "{name}.json" "{model}" "{kind}"\n'

    def count(self, name: str, request: Request, *commands: str) -> str:
        """These commands about a constant."""
        r = request
        return "".join(f'{c} {name} "{name}.json" "{r.model}" "{r.kind}" {r.low} {r.high}\n' for c in commands)

    def symbolic(self, name: str, model: str, kind: str) -> str:
        return self.safe(name, model, kind, "symbolic-preservation")

    def changed(self, name: str, text: str, old: str, new: str = "") -> None:
        """The graph of a source with one place changed."""
        self.edited(name, text, [(old, new)])

    def edited(self, name: str, text: str, edits: list[tuple[str, str]]) -> None:
        for old, new in edits:
            need(text.count(old) == 1, f"{name}: the text to change has moved")
            text = text.replace(old, new)
        (self.out / f"{name}.spock").write_text(text)
        self.graph(name, self.out / f"{name}.spock")

    def refused(self, name: str, text: str, why: str, header: str = HEADER) -> None:
        ran = self.compile(name, header + text)
        errors = re.findall(r"error[^:]*: (.*)", ran.log)
        need(ran.code == 1 and len(errors) == 1 and why in ran.log, f"{name}: expected one error with {why!r}, got\n{ran.log[:2000]}")
        print(f"refused  {name}: {why}", flush=True)

    def proved(self, name: str, text: str, roots: list[str], header: str = HEADER) -> Ran:
        """Compile, and allow only Lean's three axioms under these theorems."""
        ran = self.compile(name, self.whole(text, roots, header))
        need(ran.code == 0, f"{name}\n{ran.log[:4000]}")
        return self.audited(name, ran, roots)

    def whole(self, text: str, roots: list[str], header: str = HEADER) -> str:
        return header + text + "".join(f"#print axioms {r}\n" for r in roots)

    def audited(self, name: str, ran: Ran, roots: list[str]) -> Ran:
        found = re.findall(r"depends on axioms: \[(.*?)\]", ran.log, re.S)
        need(len(found) == len(roots) and all(set(re.split(r",\s*", f)) <= AXIOMS for f in found), f"{name}: axioms\n{ran.log}")
        return ran


def scope_of(log: str) -> str:
    return " ".join(f"{key}@{place}" for key, place in re.findall(r'\("(\w+)", (\d+)\)', log)) or "-"


def covers(scope: str) -> str:
    """SCOPE is `-`, or the settings that are not covered, as `fairness@6`."""
    left = [f'("{key}", {place})' for key, _, place in (s.partition("@") for s in scope.split() if s != "-")]
    return f"(.Projected {left[0]} [{', '.join(left[1:])}])" if left else ".Full"


def described(name: str, model: str, scope: str) -> str:
    """What a claim says beside the outcome."""
    return f'{covers(scope)} [] (SourceStatementV11.pendingOf {name}.graph "{model}")'


def counts(name: str, request: Request, said: Said) -> str:
    """The claims about a constant, written here and not by the command. The one about the programs has no upper bound."""
    place, *names = said.steps.split()
    quoted = ", ".join('"' + n + '"' for n in names)
    listed = "none" if said.steps == "-" else f"(some ⟨{place}, [{quoted}]⟩)"
    rest = f'{covers(said.scope)} []\n      {listed} (SourceStatementV11.pendingOf {name}.graph "{request.model}")'
    text = (f"example (N : Nat) (positive : 0 < N) : SafeFor {name}.context {name}.start (Int.ofNat N) := {name}.safe N positive\n"
            f'example : CountStatementV11.CountClaim {name}.graph "{request.model}" {name}.owner "{request.kind}" {request.low} {request.high}\n'
            f"      {rest} {said.deadlock} := {name}.every\n")
    if said.source:
        text += f'example : StepStatementV11.Claim {name}.graph "{request.model}" {rest} .safe := {name}.source\n'
    return text


def stated(name: str, model: str, kind: str, deadlock: str = "false", scope: str = "-") -> str:
    """The claims, written here and not by the command. `deadlock` says whether they cover it."""
    rest = described(name, model, scope)
    return (f'example : FamilyStatementV11.FamilyClaim {name}.graph "{model}" "{kind}" {rest} {deadlock} := {name}.every\n'
            f'example : SourceStatementV11.Claim {name}.graph "{model}" {rest} .safe := {name}.source\n')


def reduced(name: str, model: str, kind: str, deadlock: str, scope: str) -> str:
    """The claim, if the program is safe at every size."""
    return (f"example (safe : ∀ N, 0 < N → SafeAt {name}.program {name}.constraints {name}.start N) :\n"
            f'    FamilyStatementV11.FamilyClaim {name}.graph "{model}" "{kind}" {described(name, model, scope)} {deadlock} :=\n'
            f"  {name}.claimed safe\n")


def method(ran: Ran) -> str:
    """The method that Lean reports for the one proof in this file, with its size. `inductive` counts clauses that an author added."""
    found = re.findall(r"cutoff-enumeration \(bound=\d+\)|symbolic-preservation \([^)]*\)", ran.log)
    need(len(found) == 1, f"no method\n{ran.log[:2000]}")
    return found[0]


def strengthened(base: str, text: str) -> bool:
    """Is TEXT the source BASE with more invariants listed, more lines, and nothing taken out?"""
    listed = re.compile(r"(\s*invariants = \[)(.*)\];")
    lines = iter(text.splitlines())
    for line in base.splitlines():
        named = listed.fullmatch(line)
        if not any(line == other or named and (found := listed.fullmatch(other)) and found[2].startswith(f"{named[2]}, ")
                   for other in lines):
            return False
    return True


def outside(family: Family, name: str, request: Request) -> list[int]:
    """Which of the numbers just outside does the reader refuse? This runs it on them, if a run is cheap or ends at the reader's limit."""
    tried = [n for n in (request.low - 1, request.high + 1) if n in (0, MOST + 1)]
    ran = family.compile(f"Outside_{name}", COUNT + f'''open Lean NumberStatementV11 in
run_meta do
  let .ok g := Json.parse (← IO.FS.readFile "{name}.json") >>= Surface.decodeGraph | throwError "graph"
  let some o := ownerOf g "{request.model}" "{request.kind}" | throwError "owner"
  for n in ({tried} : List Int) do
    if let .error _ := readS (withNumber g o "{request.kind}" n) "{request.model}" then logInfo m!"refused {{n}}"
''')
    need(ran.code == 0, f"{name}: the numbers outside\n{ran.log[:2000]}")
    return [int(n) for n in re.findall(r"refused (\d+)", ran.log)]


def report(family: Family, name: str, label: str, request: Request, said: Said, ran: Ran) -> None:
    """A proof about a constant, with what it covers and what not."""
    x, refused, how = request.kind, outside(family, name, request), method(ran)
    place, *steps = said.steps.split()
    checked = ([f"step_properties@{place}: {', '.join(steps)}"] if steps else []) + (["invariants"] if "clauses=0" not in how else [])
    checked += (["deadlock"] if said.deadlock == "true" else []) + ["faults"]
    below, above = request.low - 1, request.high + 1
    left = [f"{x}={below}{' (the reader refuses it)' if below in refused else ''}" if below == 0 else f"{x} below {request.low} (not asked for)",
            f"{x} from {above} ({f'the reader refuses {above}' if above in refused else 'not asked for'})"]
    left += (["deadlock"] if said.deadlock == "false" else []) + ([said.scope] if said.scope != "-" else [])
    listed = "all admitted counts" if refused == [0, above] else "only the counts asked for"
    print(f"safe     {label} {request.domain}\n"
          f"  listed    {listed}, {x} from {request.low:,} to {request.high:,}\n"
          f"  proof     {how}\n"
          f"  checked   {'; '.join(checked)}\n"
          f"  not said  {'; '.join(left)}\n"
          f"  programs  safe for every {x} > 0, no upper bound\n"
          f"  cost      {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)


def counted(family: Family) -> None:
    """Changed copies of barrier: some fail, some are not covered, and some are safe."""
    source, model, constant, domain = BARRIER
    text = (ROOT / source).read_text()

    def asks(domain: str = domain, constant: str = constant) -> Request:
        return Request(Path(source), model, constant, *map(int, domain.split()))

    def read(name: str, domain: str = domain, constant: str = constant) -> str:
        return family.count(name, asks(domain, constant), "count_read")

    def both(name: str, domain: str = domain) -> str:
        return family.count(name, asks(domain), "count_read", "count_symbolic")

    low, high = domain.split()
    for name, (old, new, how, why) in FAILING.items():
        family.changed(name, text, old, new)
        family.refused(f"Count_{name}", both(name), why, COUNT)
        breaks = family.count(name, asks(), "count_read", "count_breaks") + f"#check @{name}.broken\n"
        ran = family.proved(f"Count_{name}_trace", breaks, [f"{name}.broken", f"{name}.refuted"], COUNT)
        need(how in ran.log, f"{name}: another failure\n{ran.log[:2000]}")
        print(f"replayed {name}: {how}, so there is no claim for {constant}={low}..{high}", flush=True)
    for name, (edits, why, other) in UNCOVERED.items():
        family.edited(name, text, edits)
        family.refused(f"Count_{name}", both(name, other or domain), why, COUNT)
    for name, edits in COVERED.items():
        family.edited(name, text, edits)
        said = Said("true", "-", "3 barrier_property", True)
        ran = family.proved(f"Count_{name}", both(name) + counts(name, asks(), said), [f"{name}.{p}" for p in COUNTED], COUNT)
        print(f"safe     barrier.spock, changed as {name}, {method(ran)}", flush=True)
    family.graph("barrier", Path(source))
    family.refused("CountSwapped", read("barrier") + read("blocked") + "attribute [local irreducible] ReadsAs in\n"
                   f'example : ReadsAs blocked.graph "{model}" "{model}" "{constant}" {low} {high} barrier.context barrier.start :=\n'
                   "  blocked.reads\n", "Type mismatch", COUNT)
    ran = family.compile("CountCertificates", COUNT + COUNT_CERTIFICATES)
    need(ran.code == 0, f"certificates\n{ran.log[:2000]}")
    print("refused  every certificate of barrier for another goal, and those of barrier for unguarded.spock", flush=True)
    ran = family.compile("CountRanges", COUNT + RANGES)
    need(ran.code == 0, f"ranges\n{ran.log[:2000]}")
    print("refused  a kind for a range with other ends", flush=True)
    family.refused("CountHolds", family.count("barrier", asks(), "count_read", "count_breaks"), "no failure at N=6", COUNT)
    family.refused("CountZero", read("barrier", "0 16777216"), "the reader compares 1 with n", COUNT)
    family.refused("CountOver", read("barrier", "1 16777217"), "a range may have over 16777216 values", COUNT)
    family.refused("CountNone", read("barrier", "9 2"), "N has no value from 9 to 2", COUNT)
    family.refused("CountOther", read("barrier", constant="M"), "model six gives M no value", COUNT)
    family.graph("tcommit", Path(COMMIT[0]))
    family.refused("CountAtoms", 'count_read tcommit "tcommit.json" "three_rms" "RM" 1 4096\n', "model three_rms gives RM no value", COUNT)
    family.changed("twice", text, "const N = 6;", "const N = 6; const N = 7;")
    family.refused("CountTwice", read("twice"), "gives N more than one value", COUNT)
    # The reader folds this sum, and the program has it as a term in N.
    family.changed("sum", text, ARRIVES, "require self.pc[p] == B0 && p < N + 1;")
    family.proved("CountSum", read("sum"), ["sum.reads"], COUNT)
    # What the reader makes of this copy is of another form up to 3, so one text covers only the numbers above.
    family.changed("forms", text, ARRIVES, "require self.pc[p] == B0 && N > 3;")
    family.refused("CountForms", read("forms"), "the reader compares 3 with n", COUNT)
    family.proved("CountAbove", read("forms", "4 16777216"), ["forms.reads"], COUNT)


def proof_of(family: Family, name: str, run: str, request: Request, said: Said) -> Ran:
    """Everything about one constant: the proof, and the claims as they are written here."""
    roots = [f"{name}.{p}" for p in COUNTED + (["today", "source"] if said.source else [])]
    return family.proved(run, family.count(name, request, "count_read", "count_symbolic") + counts(name, request, said), roots, COUNT)


def initial_choices(family: Family) -> None:
    """Large products stay symbolic. Even a later fault invalidates the entire start."""
    family.graph("product", Path("spock/specs/elevator.spock"))
    family.proved("ProductStart", family.read("product", "safety_large", "Elevator"),
                  ["product.today", "product.claimed"])
    text = (HERE / "controls/plain.spock").read_text()
    start = "State { on: { rm -> false for rm: RM } }"
    for name, guard in (("someChoices", "n == 0"), ("badChoice", "1 / (1 - n) == 1")):
        family.changed(name, text, start, f"any n in {{0, 1}} {{ require {guard}; {start} }}")
    family.proved("FilteredStart", family.read("someChoices", "three", "RM"), ["someChoices.today"])
    family.refused("FaultingStart", family.read("badChoice", "three", "RM"), "nonempty, fault-free start")


def fixed_cardinality(family: Family) -> None:
    """A legal resize can make a source assumption false before init runs."""
    for file, model, kind, size in (("tcp", "two_peers", "Peer", 1), ("disruptor_spmc", "spmc", "Writer", 2)):
        family.graph(file, Path(f"spock/specs/{file}.spock"))
        family.refused("Resize_" + file, family.read(file, model, kind), "assumption 0 is false")
        witness = family.compile("Witness_" + file, HEADER + f"""
open Surface FamilyStatementV11
def original : Graph := inputGraph% "{file}.json"
def names : List Ident := (List.range {size}).map fun i => ⟨s!"atom{{i}}", default⟩
example : fresh original "{kind}" names = true := rfl
example : readC (withAtoms original "{model}" "{kind}" names) "{model}" =
    .error (.stop (.assumptionFalse 0)) := rfl
""")
        need(witness.code == 0, witness.log[:2000])


def asked(family: Family, request: Request) -> None:
    """Answer one request."""
    name, model, kind = "request", request.model, request.kind
    path = family.graph(name, request.source)
    need(path.stat().st_size > 0, f"{request.source}: no graph")
    label = f"{request.source}::{model}"

    def done(ran: Ran) -> Ran:
        why = re.search(r"error[^:]*: (.*)", ran.log)
        need(ran.code == 0, f"open     {label if request.high is None else f'{label} {request.domain}'}: {why[1] if why else ran.log[:2000]}")
        return ran

    if request.high is not None:
        ran = done(family.compile("Read", COUNT + family.count(name, request, "count_read") + f"#check @{name}.claimed\n"))
        said = Said.read(name, ran.log)
        done(family.compile("Prove", COUNT + family.count(name, request, "count_read", "count_symbolic")))
        ran = proof_of(family, name, "Request_symbolic", request, said)
        need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"open     {label}: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
        return report(family, name, label, request, said, ran)
    label += f" {request.domain}"
    roots = [f"{name}.{p}" for p in READ + SAFE]
    ran = done(family.compile("Read", HEADER + family.read(name, model, kind) + f"#check @{name}.claimed\n"))
    deadlock = re.search(r"(true|false)\s*$", ran.log)
    need(deadlock is not None, f"{label}: another claim\n{ran.log}")
    scope = scope_of(ran.log)
    reasons = []
    for by in METHODS:
        text = family.safe(name, model, kind, by) + stated(name, model, kind, deadlock[1], scope)
        ran = family.compile(f"Request_{by.partition('-')[0]}", family.whole(text, roots))
        if ran.code == 0:
            break
        why = re.search(r"error[^:]*: (.*)", ran.log)
        reasons.append(f"  {by}: {why[1].removesuffix(' What is left:') if why else ran.log[:2000]}")
    else:
        raise SystemExit("\n".join([f"open     {label}", *reasons]))
    family.audited(name, ran, roots)
    need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"open     {label}: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
    how = "deadlock included" if deadlock[1] == "true" else "deadlock is not checked"
    how += "" if scope == "-" else f", without {scope}"
    print(f"safe     {label}, {method(ran)}, {how}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)


def assumption_controls(family: Family) -> None:
    """Both tests pass at the source and marker sizes. Only one holds for a singleton."""
    text = (HERE / "controls/plain.spock").read_text()
    for name, condition in (("populatedDomain", "!{x for x: RM}.is_empty()"), ("needsTwo", "{x for x: RM}.len() >= 2")):
        family.edited(name, text, [
            ("struct State", f"fn enough() -> Bool {{ {condition} }}\n\nstruct State"),
            ("    init =", "    assumptions = [enough];\n    init ="),
        ])
    family.proved("Populated", family.read("populatedDomain", "three", "RM"), ["populatedDomain.reads"])
    witness = family.compile("Singleton", HEADER + """
open Surface FamilyStatementV11
def needsTwo : Graph := inputGraph% "needsTwo.json"
example : (readC needsTwo "three").toOption.isSome = true := rfl
example : fresh needsTwo "RM" [⟨"free", default⟩] = true := rfl
example : readC (withAtoms needsTwo "three" "RM" [⟨"free", default⟩]) "three" =
    .error (.stop (.assumptionFalse 0)) := rfl
""")
    need(witness.code == 0, witness.log[:2000])
    family.refused("NeedsTwo", family.read("needsTwo", "three", "RM"), "(kernel) application type mismatch")


def enum_controls(family: Family) -> None:
    """Check a match in an update, then break one arm of the published invariant."""
    family.graph("lights", HERE / "controls/lights.spock")
    family.proved("Lights", family.safe("lights", "pair", "Lamp") + stated("lights", "pair", "Lamp"),
                  ["lights.every", "lights.source"])
    model, kind = "three_vouchers", "Voucher"
    family.changed("voided", (ROOT / "spock/specs/voucher_life_cycle.spock").read_text(),
                   "Done => self.v_state[v] in {Redeemed, Cancelled}", "Done => self.v_state[v] == Redeemed")
    family.refused("Voided", family.safe("voided", model, kind), "the invariants are not preserved by a step that involves 1 atom")
    breaks = family.read("voided", model, kind) + f'family_breaks voided "voided.json" "{model}"\n'
    ran = family.proved("VoidedTrace", breaks + "#check @voided.broken\n", ["voided.broken"])
    need("Outcome.violation" in ran.log and "Failure.predicateFalse 0" in ran.log, ran.log[:2000])


def linker_controls(family: Family) -> None:
    """Check the boundary of the entry scope and both linkers on real source graphs."""
    family.graph("cache", ROOT / "spock/specs/write_through_cache.spock")
    family.refused("CacheCollision", family.read("cache", "two_procs", "Adr"),
                   "fresh Adr atom Rd at size 1 fails with modules: ambiguous name Rd")
    family.graph("entry", HERE / "controls/entry.spock")
    entry = family.compile("Entry", (HERE / "controls/Entry.lean").read_text())
    need(entry.code == 0, entry.log[:4000])
    # Temporal built-ins must stay unshadowed for every fresh list of clients.
    family.graph("allocator", Path("spock/specs/simple_allocator.spock"))
    family.proved("AllocatorRead", family.read("allocator", "three_clients", "Client"),
                  [f"allocator.{p}" for p in READ])
    # Returning a kernel type error here used to hide the binder budget.
    # The same model just proved above has Set<Resource> fields when Client varies.
    family.refused("AllocatorSets", family.read("allocator", "three_clients", "Resource"),
                   "Set<Resource> binder exceeds the binder budget")
    family.proved("AllocatorBudget", """
open Surface FamilyStatementV11
def sourceGraph : Graph := inputGraph% "allocator.json"
def resources : List Ident := (List.range 21).map fun i => ⟨"fresh" ++ toString i, default⟩
theorem noFamily (scope ks pending dl) :
    ¬ FamilyClaim sourceGraph "three_clients" "Resource" scope ks pending dl := by
  have free : fresh sourceGraph "Resource" resources = true := rfl
  have blocked : readC (withAtoms sourceGraph "three_clients" "Resource" resources) "three_clients" =
      .error (.gap (.frame "binder budget")) := rfl
  intro h
  obtain ⟨_, _, _, c, ⟨load, _⟩, _⟩ := h.every 21 (by decide) resources rfl free
  rw [blocked] at load
  contradiction
""", ["noFamily"])
    # Several admission paths link this graph. Share the work, but never
    # substitute the original three-node program for the whole family.
    family.graph("replicated", Path("spock/specs/replicated_log.spock"))
    text = family.read("replicated", "mc", "Node")
    family.proved("ReplicatedRead", text, [f"replicated.{p}" for p in READ])
    family.refused("FrozenNodes", text + """
attribute [local irreducible] ReadsAs in
example : ReadsAs replicated.graph "mc" "Node" (fun _ => replicated.program 3)
    replicated.constraints replicated.start := replicated.reads
""", "Type mismatch")
    # The walk through nested expressions must finish within the default
    # heartbeat budget and preserve the omission of the spec's fairness.
    family.graph("broadcast", Path("spock/specs/acp_sb.spock"))
    text = family.read("broadcast", "three_participants", "Participant")
    family.proved("BroadcastRead", text + reduced("broadcast", "three_participants", "Participant", "false", "fairness@3"),
                  [f"broadcast.{p}" for p in READ])
    family.refused("BroadcastFull", text + reduced("broadcast", "three_participants", "Participant", "false", "-"),
                   "Type mismatch")
    family.graph("imports", ROOT / "spock/specs/par_reach.spock")
    family.graph("aliased", ROOT / "spock/specs/braf.spock")
    text = (HERE / "controls/plain.spock").read_text()
    actions = "    init = State::init;\n    next = State::next;"
    for name, spec in (("linked", "main"), ("shared", "three"), ("dependent", "main"), ("refined", "main")):
        edits = [(actions, f"    spec = {spec};"), ("model three", f"spec {spec} {{\n{actions}\n}}\nmodel three")]
        if name == "linked":
            edits += [("type RM;", "type RM;\ntype Flag = | Off | On"), ("rm -> false", "rm -> Off == On")]
        if name == "dependent":
            # The original loads. A fresh list without r1 leaves the model's binding unresolved.
            edits += [("type RM;", "type RM;\nconst LEADER: RM;"), ("rm -> false", "rm -> rm == LEADER"),
                      ("type RM = {r1, r2, r3};", "type RM = {r1, r2, r3};\n    const LEADER = r1;")]
        if name == "refined":
            # Loading a refinement matches the linker result again with a dependent failure branch.
            edits += [("    fn known", "    fn identity(self) -> State { self }\n    fn known"),
                      ("    deadlock", "    refines = [main via State::identity];\n    deadlock")]
        family.edited(name, text, edits)
    # The same binding stays fixed when RM varies and loses its referent when Site varies.
    family.edited("fixed", text, [
        ("type RM;", "type RM;\ntype Site;\nconst HOME: Site;"),
        ("type RM = {r1, r2, r3};", "type RM = {r1, r2, r3};\n    type Site = {east, west};\n    const HOME = west;"),
        ("rm -> false", "rm -> HOME != HOME"),
    ])
    family.edited("chosen", text, [
        ("type RM;", "type RM;\nconst FIRST: RM = choose p: RM { true };"),
        ("rm -> false", "rm -> FIRST != FIRST"),
    ])
    family.edited("sized", text, [
        ("type RM;", "type RM;\nconst SIZE: Int = { p for p: RM }.len();"),
        ("rm -> false", "rm -> SIZE == 3"),
    ])
    family.proved("RefinedRead", family.read("refined", "three", "RM"), [f"refined.{p}" for p in READ])
    checks = family.compile("Free", HEADER + """
open Surface FamilyStatementV11
def linked : Graph := inputGraph% "linked.json"
example : fresh linked "RM" [⟨"main", default⟩] = false := rfl
example : fresh linked "RM" [⟨"three", default⟩] = false := rfl
example : fresh linked "RM" [⟨"Off", default⟩] = false := rfl
example : fresh linked "RM" [⟨"leads_to", default⟩] = false := rfl
example : prepare (withAtoms linked "three" "RM" [⟨"main", default⟩]) "three" = .error "modules: ambiguous atom" := rfl
def imported : Graph := inputGraph% "imports.json"
example : fresh imported "Proc" [⟨"reachable", default⟩] = false := rfl
example : fresh imported "Proc" [⟨"n1", default⟩] = false := rfl
-- reachable's spec and function are only available under qualification.
example : fresh imported "Proc" [⟨"main", default⟩, ⟨"reachable_from", default⟩] = true := rfl
def aliased : Graph := inputGraph% "aliased.json"
example : fresh aliased "Symbol" [⟨"raf", default⟩] = false := rfl
example : fresh aliased "Symbol" [⟨"random_access_file", default⟩, ⟨"small", default⟩] = true := rfl
def dependent : Graph := inputGraph% "dependent.json"
example : (readC dependent "three").toOption.isSome = true := rfl
example : fresh dependent "RM" [⟨"free", default⟩] = true := rfl
example : (readC (withAtoms dependent "three" "RM" [⟨"free", default⟩]) "three").toOption = none := rfl
""")
    need(checks.code == 0, checks.log[:2000])
    family.refused("Moving", family.read("fixed", "three", "Site"), "environment: renaming Site atom west to")
    family.refused("Sized", family.read("sized", "three", "RM"), "constants: bindings change when resizing RM")
    for name in ("linked", "shared", "fixed", "chosen"):
        family.proved(name.capitalize(), family.safe(name, "three", "RM") + stated(name, "three", "RM"),
                      [f"{name}.every", f"{name}.source"])
    family.refused("Dependent", family.read("dependent", "three", "RM"), "renaming RM atom r1 to ")
    # An unresolved name in the original graph is not caused by varying the domain.
    family.changed("unbound", (family.out / "dependent.spock").read_text(), "const LEADER = r1;", "const LEADER = typo;")
    family.refused("Unbound", family.read("unbound", "three", "RM"), "admission: modules: unresolved name typo")


def map_controls(family: Family) -> None:
    """Step judge controls at the source size. These give no family credit."""
    source = Path("spock/examples/seat_reservations.spock")
    family.graph("reservations", source)
    text = (ROOT / source).read_text().replace("bookings_kept", "retained").replace("first_booking_wins", "guarded_insert")
    family.edited("renamed", text, [("{ada, bea}", "{ada, bea, cam}")])
    ran = family.compile("FamilyMapSteps", (HERE / "FamilyMapSteps.lean").read_text(), olean=True)
    need(ran.code == 0 and not ran.log.strip(), ran.log[:4000])
    family.proved("MapControls", (HERE / "MapControls.lean").read_text(),
                  [f"F0.V11.Family.MapControls.{p}" for p in ("guardedSteps", "renamedSteps", "replaced")], header="")
    print("checked guarded insertions and replayed a binding replacement at source size", flush=True)


def binding_controls(family: Family) -> None:
    """A field in either branch can supply the shape of a local binding."""
    source = HERE / "controls/permission.spock"
    family.graph("doors", source)
    conditional = "if self.latched[d] { self.position[d] } else { Open }"
    family.changed("reverse", source.read_text(), conditional, "if !self.latched[d] { Open } else { self.position[d] }")
    for name in ("doors", "reverse"):
        text = family.safe(name, "hall", "Door") + stated(name, "hall", "Door", "true")
        family.proved(name.capitalize(), text, [f"{name}.every", f"{name}.source"])
    # A local result shape alone cannot make a population-wide guard local.
    family.changed("remote", source.read_text(), "if self.latched[d]", "if all other: Door { self.latched[other] }")
    family.refused("Remote", family.safe("remote", "hall", "Door"), "no fixed number of atoms decides a step")

    source = HERE / "controls/invitations.spock"
    family.graph("guests", source)
    text = family.safe("guests", "invitations", "Guest") + stated("guests", "invitations", "Guest", "true")
    family.proved("Guests", text, ["guests.every", "guests.source"])
    # The old map suggests the right shape even when a new value is not local.
    family.changed("globalReply", source.read_text(), "update(i, true)",
                   "update(i, all j: Guest { j in self.invited })")
    family.refused("GlobalReply", family.safe("globalReply", "invitations", "Guest"),
                   "no fixed number of atoms decides a step")


def grouped_controls(family: Family) -> None:
    """Explicit enumeration can prove these same claims at the same bounds."""
    for name, model, kind in (
        ("roster", "roster", "Worker"),
        ("parcels", "parcels", "Courier"),
        ("handoff_leases", "leases", "Client"),
        ("confirmations", "confirmations", "Member"),
        ("shipments", "shipments", "Parcel"),
        ("signals", "signals", "Port"),
    ):
        family.graph(name, HERE / f"controls/{name}.spock")
        text = family.safe(name, model, kind) + f"""
open Lean in
run_cmd do
  let some (.thmInfo thm) := (← getEnv).find? `{name}.safe | throwError "missing safety theorem"
  unless thm.value.getUsedConstants.contains ``Cells.sufficient do
    throwError "{name}: expected a grouped proof"
"""
        family.proved(f"Grouped_{name}", text, [f"{name}.safe", f"{name}.every", f"{name}.source"])
        print(f"safe     {name} by grouped checks", flush=True)


def published_controls(family: Family, model: str, kind: str) -> None:
    # Prove the unchanged source, including deadlock freedom. One manager alone
    # cannot exhibit mixed decisions, so dropping the guard tests the lift.
    ran = family.proved("Published", family.safe("two_phase", model, kind) + stated("two_phase", model, kind, "true"),
                        [f"two_phase.{p}" for p in READ + SAFE])
    need(method(ran) == "cutoff-enumeration (bound=2)" and ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], ran)
    print(f"safe     published two_phase, {method(ran)}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)
    family.edited("early", (ROOT / "spock/specs/two_phase.spock").read_text(),
                  [(VOTES, ""), ("{r1, r2, r3}", "{r1, r2}")])
    family.refused("Early", family.safe("early", model, kind), "one-worker views do not suffice with 2 atoms")
    breaks = family.read("early", model, kind) + f'family_breaks early "early.json" "{model}"\n'
    ran = family.proved("EarlyTrace", breaks + "#check @early.broken\n", ["early.broken"])
    need("Failure.predicateFalse 0" in ran.log, f"early: another outcome\n{ran.log[:2000]}")


def main() -> None:
    need(len(sys.argv) in (5, 7), __doc__ or "")
    build, out, lean, dump = (Path(p).resolve() for p in sys.argv[1:5])
    request = Request.read(*sys.argv[5:]) if len(sys.argv) == 7 else None
    family = Family(build, out, lean, dump)
    for module in MODULES:
        home = FRONTEND / HOMES[module] if module in HOMES else HERE
        ran = family.compile(module, (home / f"{module}.lean").read_text(), olean=True)
        need(ran.code == 0 and not ran.log.strip(), f"{module}\n{ran.log[:4000]}")
        print(f"compiled {module} {ran.cpu:.1f} CPU s", flush=True)

    if request:
        return asked(family, request)

    map_controls(family)
    pinned = {r["entry"]: r for r in csv.DictReader((FRONTEND.parent / "census/files.tsv").open(), delimiter="\t")}
    for row in csv.DictReader((HERE / "targets.tsv").open(), delimiter="\t"):
        entry, proof, base = row["entry"], row["proof"], row["base"]
        request = Request.read(f"{entry}::{row['model']}", row["domain"])
        model, kind = request.model, request.kind
        need(proof in (*METHODS, "read") and row["deadlock"] in ("true", "false"), f"{entry}: {row}")
        need(row["counts"] == ("every" if request.high is None else "admitted"), f"{entry}: {row}")
        name, origin = Path(entry).stem, entry if base == "-" else base
        path = family.graph(name, Path(entry))  # the graph holds the path as given
        need(hashlib.sha256((ROOT / origin).read_bytes()).hexdigest() == pinned[origin]["source_sha256"], f"{origin}: source drift")
        if base == "-":
            need(hashlib.sha256(path.read_bytes().rstrip(b"\n")).hexdigest() == pinned[entry]["graph_sha256"], f"{entry}: graph drift")
        else:
            need(strengthened((ROOT / base).read_text(), (ROOT / entry).read_text()), f"{entry} is not {base} with more invariants")
        if request.high is not None:
            need(proof == "symbolic-preservation" and base == "-", f"{entry}: {row}")
            said = Said(row["deadlock"], row["scope"], row["steps"], True)
            ran = proof_of(family, name, f"Target_{name}_count", request, said)
            need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"{name}: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
            need(outside(family, name, request) == [0, request.high + 1], f"{entry}: the reader admits another number")
            report(family, name, f"{entry}::{model}", request, said, ran)
            continue
        if proof in METHODS:
            text, parts = family.safe(name, model, kind, proof) + stated(name, model, kind, row["deadlock"], row["scope"]), READ + SAFE
        else:
            text = family.read(name, model, kind) + reduced(name, model, kind, row["deadlock"], row["scope"])
            parts = READ
        ran = family.proved(f"Target_{name}_{proof.partition('-')[0]}", text, [f"{name}.{p}" for p in parts])
        need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"{name}: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
        by = "" if base == "-" else ", with the author's clauses"
        if proof in METHODS:
            found = method(ran)
            need(found.startswith(proof), f"{name}: proved by {found}")
            # Adding the author's inductive clauses used to force a third
            # manager and could exhaust the target budget on this benchmark.
            if name == "two_phase_inductive":
                need(found == "cutoff-enumeration (bound=2)", f"{name}: expected two managers, got {found}")
            by += f", {found}"
        print(f"{'safe' if proof in METHODS else proof}     {entry}::{model} {row['domain']}{by}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)

    assumption_controls(family)
    linker_controls(family)
    enum_controls(family)
    counted(family)
    for domain in ("RM=0..", "RM=3..", "RM", "N=0..16777216", "N=9..2"):
        try:
            Request.read(f"{COMMIT[0]}::{COMMIT[1]}", domain)
        except SystemExit as why:
            print(f"refused  the domain {domain}: {why}", flush=True)
        else:
            raise SystemExit(f"the domain {domain} was accepted")
    initial_choices(family)
    fixed_cardinality(family)
    grouped_controls(family)
    # Without the guard, two atoms are enough to break the invariant. The trace is replayed on the three of the source.
    entry, model, kind = COMMIT
    text = (ROOT / entry).read_text()
    family.changed("broken", text, GUARD)
    family.refused("Broken", family.safe("broken", model, kind), "the invariants are not preserved by a step that involves 2 atoms")
    breaks = family.read("broken", model, kind) + f'family_breaks broken "broken.json" "{model}"\n'
    ran = family.proved("BrokenTrace", breaks + "#check @broken.broken\n", ["broken.broken"])
    need("Outcome.violation" in ran.log and "Failure.predicateFalse 0" in ran.log, f"broken: another outcome\n{ran.log[:2000]}")
    print("replayed a trace of broken.spock that ends where the invariant is false", flush=True)
    # The bridge of one source is none of the other.
    whole = family.read("tcommit", model, kind) + family.read("broken", model, kind)
    # Lean compares the two programs as they stand. With `ReadsAs` open it would run both readers.
    family.refused("Swapped", whole + "attribute [local irreducible] ReadsAs in\n"
                   f'example : ReadsAs broken.graph "{model}" "{kind}" tcommit.program tcommit.constraints '
                   "tcommit.start := broken.reads\n", "Type mismatch")
    family.refused("Fixed", family.read("tcommit", model, "RMState"), "does not give RMState its atoms once")
    for name in ("plain", "named", "inner", "late", "some", "stuck", "sized", "symmetric"):
        family.graph(name, HERE / f"controls/{name}.spock")
    family.proved("Plain", family.safe("plain", "three", kind) + stated("plain", "three", kind), ["plain.every", "plain.source"])
    print("safe     controls/plain.spock", flush=True)
    # Exercise cutoff directly, even when the driver closes the tuple by symbolic preservation.
    family.graph("flags", HERE / "controls/tuple.spock")
    family.proved("TupleCutoff", family.safe("flags", "pair", "Node") + stated("flags", "pair", "Node"),
                  ["flags.every", "flags.source"])
    # A value of the model that names a constructor also asks whether an atom has that name.
    family.graph("riders", HERE / "controls/riders.spock")
    family.proved("Riders", family.safe("riders", "riders", "Rider") + stated("riders", "riders", "Rider", "true"),
                  ["riders.every", "riders.source"])
    print("safe     controls/riders.spock", flush=True)
    # Admission looks at the names of the atoms here, and the claim says that symmetry is not covered.
    family.proved("Symmetric", family.safe("symmetric", "three", kind) + stated("symmetric", "three", kind, scope="symmetry@4"),
                  ["symmetric.every", "symmetric.source"])
    print("safe     controls/symmetric.spock", flush=True)
    family.refused("Named", family.read("named", "three", kind), "unknown name r1")
    family.refused("Inner", family.read("inner", "three", kind), "(kernel) application type mismatch")
    family.refused("Sized", family.read("sized", "three", kind), "constants: bindings change when resizing RM")
    family.refused("Late", family.safe("late", "three", kind), "the invariants are not preserved by a step that involves 3 atoms")
    family.refused("Some", family.safe("some", "three", kind), "no fixed number of atoms decides a step")
    family.refused("Stuck", family.safe("stuck", "three", kind), "the invariants allow a state without a step, seen on 1 atom")
    ran = family.proved("StuckTrace", family.read("stuck", "three", kind) + 'family_breaks stuck "stuck.json" "three"\n'
                        "#check @stuck.broken\n", ["stuck.broken"])
    need("Failure.deadlock" in ran.log, f"stuck: another outcome\n{ran.log[:2000]}")
    binding_controls(family)
    published_controls(family, model, kind)
    text = (HERE / "models/two_phase_inductive.spock").read_text()
    family.changed("unvoted", text, VOTES)
    family.refused("Unvoted", family.safe("unvoted", model, kind), "the invariants are not preserved by a step that involves 1 atom")
    # The other method, which looks at no state. A clause that holds because of one atom among all is no obstacle to it.
    family.refused("BrokenSymbolic", family.symbolic("broken", model, kind), "consistent does not hold after a step")
    ran = family.compile("Certificates", HEADER + CERTIFICATES)
    need(ran.code == 0, f"certificates\n{ran.log[:2000]}")
    print("refused  every certificate of tcommit for another goal, and that of commit for broken.spock", flush=True)
    family.proved("SomeSymbolic", family.symbolic("some", "three", kind) + stated("some", "three", kind), ["some.every", "some.source"])
    print("safe     controls/some.spock, symbolic-preservation", flush=True)
    family.refused("StuckSymbolic", family.symbolic("stuck", "three", kind), STUCK)
    family.refused("SetsSymbolic", family.symbolic("two_phase_inductive", model, kind), "which has no kind here")
    # two_phase_btm is refused as published, without any one clause of the author, and with a broken action.
    family.refused("BtmPublished", family.symbolic("two_phase_btm", model, kind), STUCK)
    text = (HERE / "models/two_phase_btm_inductive.spock").read_text()
    for clause, why in CLAUSES.items():
        family.changed(f"without_{clause}", text, f"        State::{clause},\n")
        family.refused(f"Without_{clause}", family.symbolic(f"without_{clause}", model, kind), why)
    family.changed("endless", text, STOP)
    family.refused("Endless", family.symbolic("endless", model, kind), STUCK)
    # Here the invariant itself is false. The search blames `consistency`, and a real trace to two decisions is replayed.
    family.changed("unchecked", text, CHECKED)
    family.refused("Unchecked", family.symbolic("unchecked", model, kind), "consistency does not hold after a step")
    ran = family.proved("UncheckedTrace", family.read("unchecked", model, kind) + f'family_breaks unchecked "unchecked.json" "{model}"\n'
                        "#check @unchecked.broken\n", ["unchecked.broken"])
    need("Outcome.violation" in ran.log and "Failure.predicateFalse 0" in ran.log, f"unchecked: another outcome\n{ran.log[:2000]}")
    print("replayed a trace of unchecked.spock that ends where consistency is false", flush=True)
    # The reader has no limit on the number of atoms. This runs it past the 4,096 that it once had.
    ran = family.compile("Many", HEADER + f'''open Lean in
run_meta do
  let .ok g := Json.parse (← IO.FS.readFile "tcommit.json") >>= Surface.decodeGraph | throwError "graph"
  let many := (List.range 4097).map fun i => (⟨s!"atom{{i}}", default⟩ : Surface.Ident)
  match prepare (FamilyStatementV11.withAtoms g "{model}" "{kind}" many) "{model}" with
  | .ok (plan, fs) => match loadWith plan "{model}" (fs.map fun f => (f.kind, f.name)) with
    | .ok _ => pure ()
    | .gap (.frame w) => throwError w
    | _ => throwError "another gap"
  | .error e => throwError e
''')
    need(ran.code == 0, f"many\n{ran.log[:2000]}")
    print("observed the reader takes 4,097 atoms", flush=True)


if __name__ == "__main__":
    main()

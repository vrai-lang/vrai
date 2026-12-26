"""Prove models safe for every number of elements of one type, and check that changed models are refused.

    python3 -B run.py BUILD OUT LEAN DUMP [FILE::MODEL TYPE=1..]

BUILD holds the library that `just build` makes, and OUT must not exist yet. A request names a source, a model, the type that varies
and the numbers of its elements. These are all numbers from 1 up, and no other domain is accepted: an upper bound would be another
claim. Nothing else about a model is given to Lean, and the source is not changed. The two methods are tried in turn. A request ends
as `safe`, with the method and its size, or as `open`, with the reason of each.

Without a request, every row of targets.tsv runs, and then the controls. Its other columns say what must come out: the method that
proves the model, or `read` if only the reader's part is proved, and whether the claim covers deadlock, and the settings that the
claim names as not covered, with their places. The source is the pinned one of the census. If it has
a `base`, then an author wrote more clauses into a copy of that pinned source, and such a proof is no automatic one.

The bridge for a constant that varies has its own part in the controls, `counted`. It proves no model safe yet, and a request cannot ask for it.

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
MODULES = ("WideAbstract FamilyStatementV11 FamilyReader FamilyLoad FamilyEval FamilyBridge FamilyRead FamilyShape FamilyExpr "
           "FamilyWindow FamilyAct FamilySafe FamilyProve FamilyBreak FamilyKind FamilyForm FamilyPath FamilyClose FamilyInduct "
           "FamilySymbolic NumberStatementV11 CountStatementV11 CountReader CountEval CountRead CountBreak").split()
METHODS = {"symbolic-preservation": "family_symbolic", "cutoff-enumeration": "family_safe"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
READ, SAFE = "varies described reads today claimed".split(), "safe every source".split()
# The heartbeat limit is Lean's default.
HEADER = "import FamilySymbolic\nimport FamilyBreak\nset_option maxRecDepth 65536\nopen F0.V11 F0.V11.Family\n"
COUNT = "import CountBreak\nset_option maxRecDepth 65536\nopen F0.V11 F0.V11.Count\n"  # the bridge for a constant, in the same way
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
# The bridge for a constant: the model, its constant and every number that the reader takes for it.
BARRIER = ("spock/specs/barrier.spock", "six", "N", "1 16777216")
COUNTED = "owned once reads described claimed today".split()
ARRIVES, OPENS = "require self.pc[p] == B0;", "        require all p: Proc { self.pc[p] == B1 };\n"
# Changed copies that fail at the number of the source, and how.
FAILING = {
    "blocked": (ARRIVES, "require self.pc[p] == B0 && exists q: Proc { q != p && self.pc[q] == B0 };", "deadlock"),
    "shut": ("            self.b1(),\n", "", "deadlock"),
    "unguarded": (OPENS, "", "stepPropertyFalse 0"),
    "backwards": ("==> next.pc[q] == B1", "==> next.pc[q] == B0", "stepPropertyFalse 0"),
}
# A certificate closes its own goal and no other, and the one for the changed action does not close the goal of the changed source.
CERTIFICATES = '''open Lean Meta in
run_meta do
  let load (path : String) : MetaM Asked := do taskOf (← graphAt path) "three_rms" "RM"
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


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


@dataclass(frozen=True)
class Request:
    source: Path  # from the root of the repository, or absolute
    model: str
    kind: str

    @classmethod
    def read(cls, target: str, domain: str) -> "Request":
        source, _, model = target.rpartition("::")
        found = re.fullmatch(r"(\w+)=(\d+)\.\.(\d*)", domain)
        need(bool(source and re.fullmatch(r"\w+", model)) and found is not None, "a request is FILE::MODEL TYPE=1..")
        need(not found[3], f"{domain}: a proof for every size has no upper bound")
        need(int(found[2]) == 1, f"{domain}: only the numbers from 1 up are covered")
        return cls(Path(source), model, found[1])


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

    def symbolic(self, name: str, model: str, kind: str) -> str:
        return self.safe(name, model, kind, "symbolic-preservation")

    def changed(self, name: str, text: str, old: str, new: str = "") -> None:
        """The graph of a source with one place changed."""
        need(text.count(old) == 1, f"{name}: the text to change has moved")
        (self.out / f"{name}.spock").write_text(text.replace(old, new))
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


def described(name: str, model: str, scope: str) -> str:
    """What a claim says beside the outcome. SCOPE is `-`, or the settings that are not covered, as `fairness@6`."""
    left = [f'("{key}", {place})' for key, _, place in (s.partition("@") for s in scope.split() if s != "-")]
    covers = f"(.Projected {left[0]} [{', '.join(left[1:])}])" if left else ".Full"
    return f'{covers} [] (SourceStatementV11.pendingOf {name}.graph "{model}")'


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


def counted(family: Family) -> None:
    """The bridge for a constant, on barrier and on changed copies of it. No model is proved safe here."""
    source, model, constant, domain = BARRIER
    text = (ROOT / source).read_text()

    def read(name: str, domain: str = domain, constant: str = constant, command: str = "count_read") -> str:
        return f'{command} {name} "{name}.json" "{model}" "{constant}" {domain}\n'

    family.graph("barrier", Path(source))
    low, high = domain.split()
    # The claim, written here and not by the command, if both programs start and are safe for every number.
    claim = (f'example : barrier.owner = "{model}" := rfl\n'
             f"example (safe : ∀ n, {low} ≤ n → n ≤ {high} → SafeFor barrier.context barrier.start n) :\n"
             f'    CountStatementV11.CountClaim barrier.graph "{model}" "{model}" "{constant}" {low} {high} .Full []\n'
             f'      (some ⟨3, ["barrier_property"]⟩) (SourceStatementV11.pendingOf barrier.graph "{model}") true :=\n'
             f"  barrier.claimed safe\n")
    ran = family.proved("Count", read("barrier") + claim, [f"barrier.{p}" for p in COUNTED], COUNT)
    need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"barrier: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
    print(f"read     {source}::{model} {constant}={low}..{high}, not proved safe: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)

    for name, (old, new, how) in FAILING.items():
        family.changed(name, text, old, new)
        both = read(name) + read(name, command="count_breaks") + f"#check @{name}.broken\n"
        ran = family.proved(f"Count_{name}", both, [f"{name}.broken", f"{name}.refuted"], COUNT)
        need(how in ran.log, f"{name}: another failure\n{ran.log[:2000]}")
        print(f"replayed {name}: {how}, so there is no claim for {constant}={low}..{high}", flush=True)
    family.refused("CountSwapped", read("barrier") + read("blocked") + "attribute [local irreducible] ReadsAs in\n"
                   f'example : ReadsAs blocked.graph "{model}" "{model}" "{constant}" {low} {high} barrier.context barrier.start :=\n'
                   "  blocked.reads\n", "Type mismatch", COUNT)
    family.refused("CountHolds", read("barrier") + read("barrier", command="count_breaks"), "no failure at N=6", COUNT)
    family.refused("CountZero", read("barrier", "0 16777216"), "no order of 1 and n for every number", COUNT)
    family.refused("CountOver", read("barrier", "1 16777217"), "a range may have over 16777216 values", COUNT)
    family.refused("CountNone", read("barrier", "9 2"), "N has no value from 9 to 2", COUNT)
    family.refused("CountOther", read("barrier", constant="M"), "model six gives M no value", COUNT)
    family.changed("twice", text, "const N = 6;", "const N = 6; const N = 7;")
    family.refused("CountTwice", read("twice"), "gives N more than one value", COUNT)
    # The evaluator has no proof for this sum, and the kernel lets nothing else through.
    family.changed("sum", text, ARRIVES, "require self.pc[p] == B0 && p < N + 1;")
    family.refused("CountSum", read("sum"), "(kernel) application type mismatch", COUNT)
    # What the reader makes of this copy is of another form up to 3, so one text covers only the numbers above.
    family.changed("forms", text, ARRIVES, "require self.pc[p] == B0 && N > 3;")
    family.refused("CountForms", read("forms"), "no order of 3 and n for every number", COUNT)
    family.proved("CountAbove", read("forms", "4 16777216"), ["forms.reads"], COUNT)


def asked(family: Family, request: Request) -> None:
    """Answer one request."""
    name, model, kind = "request", request.model, request.kind
    path = family.graph(name, request.source)
    need(path.stat().st_size > 0, f"{request.source}: no graph")
    roots = [f"{name}.{p}" for p in READ + SAFE]
    label = f"{request.source}::{model} {kind}=1.."

    def done(ran: Ran) -> Ran:
        why = re.search(r"error[^:]*: (.*)", ran.log)
        need(ran.code == 0, f"open     {label}: {why[1] if why else ran.log[:2000]}")
        return ran

    ran = done(family.compile("Read", HEADER + family.read(name, model, kind) + f"#check @{name}.claimed\n"))
    deadlock = re.search(r"(true|false)\s*$", ran.log)
    need(deadlock is not None, f"{label}: another claim\n{ran.log}")
    scope = " ".join(f"{key}@{place}" for key, place in re.findall(r'\("(\w+)", (\d+)\)', ran.log)) or "-"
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
    covers = "deadlock included" if deadlock[1] == "true" else "deadlock is not checked"
    covers += "" if scope == "-" else f", without {scope}"
    print(f"safe     {label}, {method(ran)}, {covers}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)


def main() -> None:
    need(len(sys.argv) in (5, 7), __doc__ or "")
    build, out, lean, dump = (Path(p).resolve() for p in sys.argv[1:5])
    request = Request.read(*sys.argv[5:]) if len(sys.argv) == 7 else None
    family = Family(build, out, lean, dump)
    for module in MODULES:
        home = FRONTEND / "v11_number" if module == "NumberStatementV11" else HERE
        ran = family.compile(module, (home / f"{module}.lean").read_text(), olean=True)
        need(ran.code == 0 and not ran.log.strip(), f"{module}\n{ran.log[:4000]}")
        print(f"compiled {module} {ran.cpu:.1f} CPU s", flush=True)

    if request:
        return asked(family, request)

    pinned = {r["entry"]: r for r in csv.DictReader((FRONTEND.parent / "census/files.tsv").open(), delimiter="\t")}
    for row in csv.DictReader((HERE / "targets.tsv").open(), delimiter="\t"):
        entry, proof, base = row["entry"], row["proof"], row["base"]
        request = Request.read(f"{entry}::{row['model']}", row["domain"])
        model, kind = request.model, request.kind
        need(proof in (*METHODS, "read") and row["deadlock"] in ("true", "false"), f"{entry}: {row}")
        name, origin = Path(entry).stem, entry if base == "-" else base
        path = family.graph(name, Path(entry))  # the graph holds the path as given
        need(hashlib.sha256((ROOT / origin).read_bytes()).hexdigest() == pinned[origin]["source_sha256"], f"{origin}: source drift")
        if base == "-":
            need(hashlib.sha256(path.read_bytes().rstrip(b"\n")).hexdigest() == pinned[entry]["graph_sha256"], f"{entry}: graph drift")
        else:
            need(strengthened((ROOT / base).read_text(), (ROOT / entry).read_text()), f"{entry} is not {base} with more invariants")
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
            by += f", {found}"
        print(f"{'safe' if proof in METHODS else proof}     {entry}::{model} {row['domain']}{by}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)

    counted(family)
    for domain in ("RM=1..4096", "RM=0..", "RM=3..", "RM"):
        try:
            Request.read(f"{COMMIT[0]}::{COMMIT[1]}", domain)
        except SystemExit as why:
            print(f"refused  the domain {domain}: {why}", flush=True)
        else:
            raise SystemExit(f"the domain {domain} was accepted")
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
    # Admission looks at the names of the atoms here, and the claim says that symmetry is not covered.
    family.proved("Symmetric", family.safe("symmetric", "three", kind) + stated("symmetric", "three", kind, scope="symmetry@4"),
                  ["symmetric.every", "symmetric.source"])
    print("safe     controls/symmetric.spock", flush=True)
    family.refused("Named", family.read("named", "three", kind), "unknown name r1")
    family.refused("Inner", family.read("inner", "three", kind), "(kernel) application type mismatch")
    family.refused("Sized", family.read("sized", "three", kind), "(kernel) application type mismatch")
    family.refused("Late", family.safe("late", "three", kind), "the invariants are not preserved by a step that involves 3 atoms")
    family.refused("Some", family.safe("some", "three", kind), "no fixed number of atoms decides a step")
    family.refused("Stuck", family.safe("stuck", "three", kind), "the invariants allow a state without a step, seen on 1 atom")
    ran = family.proved("StuckTrace", family.read("stuck", "three", kind) + 'family_breaks stuck "stuck.json" "three"\n'
                        "#check @stuck.broken\n", ["stuck.broken"])
    need("Failure.deadlock" in ran.log, f"stuck: another outcome\n{ran.log[:2000]}")
    # As published, the invariant of two_phase is true but not inductive. With the author's invariants, a commit without all votes fails.
    family.refused("Published", family.safe("two_phase", model, kind), "the invariants allow a state without a step, seen on 1 atom")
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

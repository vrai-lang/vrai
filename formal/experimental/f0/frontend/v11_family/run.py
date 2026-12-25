"""Prove models safe for every number of elements of one type, and check that changed models are refused.

    python3 -B run.py BUILD OUT LEAN DUMP

BUILD holds the library that `just build` makes, and OUT must not exist yet. A row of targets.tsv is a request: a source, a model
and the type that varies. Nothing else about a model is given to Lean, and the source is the pinned one of the census. The
last column says what must come out: `safe`, or `read` if only the reader's part is proved and `p.claimed` still asks for safety.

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
MODULES = ("WideAbstract V11Wide FamilyStatementV11 FamilyReader FamilyLoad FamilyBridge FamilyRead FamilyShape FamilyExpr "
           "FamilyWindow FamilyAct FamilySafe FamilyProve FamilyBreak").split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
READ, SAFE = "varies described reads today claimed".split(), "safe every source".split()
# The heartbeat limit is Lean's default.
HEADER = "import FamilyProve\nimport FamilyBreak\nset_option maxRecDepth 65536\nopen F0.V11 F0.V11.Family\n"
LIMIT = (600, 8000)  # CPU seconds and MB for a target
COMMIT = ("spock/specs/tcommit.spock", "three_rms", "RM")
GUARD = " && self.can_commit()"


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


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

    def safe(self, name: str, model: str, kind: str) -> str:
        return self.read(name, model, kind) + f'family_safe {name} "{name}.json" "{model}" "{kind}"\n'

    def refused(self, name: str, text: str, why: str) -> None:
        ran = self.compile(name, HEADER + text)
        errors = re.findall(r"error[^:]*: (.*)", ran.log)
        need(ran.code == 1 and len(errors) == 1 and why in ran.log, f"{name}: expected one error with {why!r}, got\n{ran.log[:2000]}")
        print(f"refused  {name}: {why}", flush=True)

    def proved(self, name: str, text: str, roots: list[str]) -> Ran:
        """Compile, and allow only Lean's three axioms under these theorems."""
        ran = self.compile(name, HEADER + text + "".join(f"#print axioms {r}\n" for r in roots))
        need(ran.code == 0, f"{name}\n{ran.log[:4000]}")
        found = re.findall(r"depends on axioms: \[(.*?)\]", ran.log, re.S)
        need(len(found) == len(roots) and all(set(re.split(r",\s*", f)) <= AXIOMS for f in found), f"{name}: axioms\n{ran.log}")
        return ran


def stated(name: str, model: str, kind: str) -> str:
    """The claims, written here and not by the command. `false`: deadlock is not checked."""
    rest = f'.Full [] (SourceStatementV11.pendingOf {name}.graph "{model}")'
    return (f'example : FamilyStatementV11.FamilyClaim {name}.graph "{model}" "{kind}" {rest} false := {name}.every\n'
            f'example : SourceStatementV11.Claim {name}.graph "{model}" {rest} .safe := {name}.source\n')


def main() -> None:
    build, out, lean, dump = (Path(p).resolve() for p in sys.argv[1:5])
    family = Family(build, out, lean, dump)
    for module in MODULES:
        ran = family.compile(module, (HERE / f"{module}.lean").read_text(), olean=True)
        need(ran.code == 0 and not ran.log.strip(), f"{module}\n{ran.log[:4000]}")
        print(f"compiled {module} {ran.cpu:.1f} CPU s", flush=True)

    pinned = {r["entry"]: r for r in csv.DictReader((FRONTEND.parent / "census/files.tsv").open(), delimiter="\t")}
    for row in csv.DictReader((HERE / "targets.tsv").open(), delimiter="\t"):
        entry, model, kind, proof = row["entry"], row["model"], row["type"], row["proof"]
        need(proof in ("safe", "read"), f"{entry}: {proof}")
        name = Path(entry).stem
        path = family.graph(name, Path(entry))  # the graph holds the path as given
        source = hashlib.sha256((ROOT / entry).read_bytes()).hexdigest()
        graph = hashlib.sha256(path.read_bytes().rstrip(b"\n")).hexdigest()
        need((source, graph) == (pinned[entry]["source_sha256"], pinned[entry]["graph_sha256"]), f"{name}: hash drift")
        if proof == "safe":
            text, parts = family.safe(name, model, kind) + stated(name, model, kind), READ + SAFE
        else:
            text, parts = family.read(name, model, kind), READ
        ran = family.proved(f"Target_{name}", text, [f"{name}.{p}" for p in parts])
        need(ran.cpu <= LIMIT[0] and ran.peak <= LIMIT[1], f"{name}: {ran.cpu:.0f} CPU s, {ran.peak:.0f} MB")
        print(f"{proof}     {entry}::{model} for every number of {kind}: {ran.cpu:.1f} CPU s, {ran.peak:.0f} MB", flush=True)

    # Without the guard, two atoms are enough to break the invariant. The trace is replayed on the three of the source.
    entry, model, kind = COMMIT
    text = (ROOT / entry).read_text()
    need(text.count(GUARD) == 1, "the guard of commit has moved")
    (out / "broken.spock").write_text(text.replace(GUARD, ""))
    family.graph("broken", out / "broken.spock")
    family.refused("Broken", family.safe("broken", model, kind), "the invariants are not preserved by a step that involves 2 atoms")
    breaks = family.read("broken", model, kind) + f'family_breaks broken "broken.json" "{model}"\n'
    ran = family.proved("BrokenTrace", breaks + "#check @broken.broken\n", ["broken.broken"])
    need("Outcome.violation" in ran.log and "Failure.predicateFalse 0" in ran.log, f"broken: another outcome\n{ran.log[:2000]}")
    print("replayed a trace of broken.spock that ends where the invariant is false", flush=True)
    # The bridge of one source is none of the other.
    whole = family.read("tcommit", model, kind) + family.read("broken", model, kind)
    family.refused("Swapped", whole + f'example : ReadsAs broken.graph "{model}" "{kind}" tcommit.program tcommit.constraints '
                   "tcommit.start := broken.reads\n", "Type mismatch")
    family.refused("Fixed", family.read("tcommit", model, "RMState"), "does not give RMState its atoms once")
    for name in ("plain", "named", "inner", "late", "some", "stuck"):
        family.graph(name, HERE / f"controls/{name}.spock")
    family.proved("Plain", family.safe("plain", "three", kind) + stated("plain", "three", kind), ["plain.every", "plain.source"])
    print("safe     controls/plain.spock", flush=True)
    family.refused("Named", family.read("named", "three", kind), "unknown name r1")
    family.refused("Inner", family.read("inner", "three", kind), "(kernel) application type mismatch")
    family.refused("Late", family.safe("late", "three", kind), "the invariants are not preserved by a step that involves 3 atoms")
    family.refused("Some", family.safe("some", "three", kind), "no fixed number of atoms decides a step")
    family.refused("Stuck", family.safe("stuck", "three", kind), "the model checks deadlock, which is not covered")
    # Today's reader stops at 4,096 atoms, and this is why the claim is not about it.
    ran = family.compile("Limit", HEADER + f'''open Lean in
run_meta do
  let .ok g := Json.parse (← IO.FS.readFile "tcommit.json") >>= Surface.decodeGraph | throwError "graph"
  let answer (n : Nat) : String :=
    match prepare (FamilyStatementV11.withAtoms g "{model}" "{kind}" ((List.range n).map fun i => ⟨s!"atom{{i}}", default⟩)) "{model}" with
    | .ok (plan, fs) => match loadWith plan "{model}" (fs.map fun f => (f.kind, f.name)) with
      | .ok _ => "read"
      | .gap (.frame w) => w
      | _ => "another gap"
    | .error e => e
  unless answer 64 == "read" do throwError answer 64
  unless answer (budgetSet + 1) == "binder budget" do throwError answer (budgetSet + 1)
''')
    need(ran.code == 0, f"limit\n{ran.log[:2000]}")
    print("observed today's reader refuses 4,097 atoms: binder budget", flush=True)


if __name__ == "__main__":
    main()

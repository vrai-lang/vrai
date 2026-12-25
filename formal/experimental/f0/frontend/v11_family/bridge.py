"""Read a model at every size of one of its types, and check that a changed model is told apart.

    python3 -B bridge.py BUILD OUT LEAN DUMP

BUILD holds the library that `just build` makes, and OUT must not exist yet. A row of targets.tsv is a request: a source, a model
and the type that varies. Nothing else about a model is given to Lean, and the source is the pinned one of the census.

This is the reader's part of a family claim. No safety is proved here: `p.claimed` of a target still asks for it.
"""
import csv
import hashlib
import os
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND, ROOT = HERE.parent, HERE.parents[4]
MODULES = "WideAbstract V11Wide FamilyStatementV11 FamilyReader FamilyLoad FamilyBridge FamilyRead".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PARTS = "varies described reads today claimed".split()
HEADER = "import FamilyRead\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\nopen F0.V11 F0.V11.Family\n"
COMMIT = ("spock/specs/tcommit.spock", "three_rms", "RM")
GUARD = " && self.can_commit()"


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


class Bridge:
    def __init__(self, build: Path, out: Path, lean: Path, dump: Path) -> None:
        self.build, self.out, self.lean, self.dump = build, out, lean, dump
        out.mkdir(parents=True)
        self.lib = out / "lib"
        self.lib.mkdir()

    def compile(self, name: str, text: str, olean: bool = False) -> tuple[int, str, float]:
        """One Lean process. Its exit code, its output and its CPU seconds."""
        source = self.out / f"{name}.lean"
        source.write_text(text)
        env = dict(os.environ, LEAN_PATH=f"{self.build / 'lib'}:{self.lib}")
        extra = ["-o", self.lib / f"{name}.olean"] if olean else []
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        run = subprocess.run([self.lean, "-j2", "-s65536", "-M8000", "-DwarningAsError=true", *extra, source.name],
                             cwd=self.out, env=env, capture_output=True, text=True)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        log = run.stdout + run.stderr
        (self.out / f"{name}.log").write_text(log)
        return run.returncode, log, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime

    def graph(self, name: str, source: Path) -> Path:
        path = self.out / f"{name}.json"
        path.write_bytes(subprocess.check_output([self.dump, source], cwd=ROOT, timeout=60))
        return path

    def read(self, name: str, model: str, kind: str) -> str:
        return f'family_read {name} "{name}.json" "{model}" "{kind}"\n'

    def refused(self, name: str, text: str, why: str) -> None:
        code, log, _ = self.compile(name, HEADER + text)
        errors = re.findall(r"error[^:]*: (.*)", log)
        need(code == 1 and len(errors) == 1 and why in log, f"{name}: expected one error with {why!r}, got\n{log[:2000]}")
        print(f"refused  {name}: {why}", flush=True)


def main() -> None:
    build, out, lean, dump = (Path(p).resolve() for p in sys.argv[1:5])
    bridge = Bridge(build, out, lean, dump)
    for module in MODULES:
        code, log, cpu = bridge.compile(module, (HERE / f"{module}.lean").read_text(), olean=True)
        need(code == 0 and not log.strip(), f"{module}\n{log[:4000]}")
        print(f"compiled {module} {cpu:.1f} CPU s", flush=True)

    pinned = {r["entry"]: r for r in csv.DictReader((FRONTEND.parent / "census/files.tsv").open(), delimiter="\t")}
    for row in csv.DictReader((HERE / "targets.tsv").open(), delimiter="\t"):
        name = Path(row["entry"]).stem
        path = bridge.graph(name, Path(row["entry"]))  # the graph holds the path as given
        source = hashlib.sha256((ROOT / row["entry"]).read_bytes()).hexdigest()
        graph = hashlib.sha256(path.read_bytes().rstrip(b"\n")).hexdigest()
        need((source, graph) == (pinned[row["entry"]]["source_sha256"], pinned[row["entry"]]["graph_sha256"]), f"{name}: hash drift")
        start = time.monotonic()
        code, log, cpu = bridge.compile(f"Read_{name}", HEADER + bridge.read(name, row["model"], row["type"])
                                        + "".join(f"#print axioms {name}.{p}\n" for p in PARTS))
        need(code == 0, f"{name}\n{log[:4000]}")
        found = re.findall(r"depends on axioms: \[(.*?)\]", log, re.S)
        need(len(found) == len(PARTS) and all(set(re.split(r",\s*", f)) <= AXIOMS for f in found), f"{name}: axioms\n{log}")
        print(f"read     {row['entry']}::{row['model']} for every number of {row['type']}: "
              f"{cpu:.1f} CPU s, {time.monotonic() - start:.1f} s", flush=True)

    # A changed guard gives another program at every size, so the bridge of one source is none of the other.
    entry, model, kind = COMMIT
    text = (ROOT / entry).read_text()
    need(text.count(GUARD) == 1, "the guard of commit has moved")
    (out / "broken.spock").write_text(text.replace(GUARD, ""))
    bridge.graph("broken", out / "broken.spock")
    whole = bridge.read("tcommit", model, kind) + bridge.read("broken", model, kind)
    code, log, _ = bridge.compile("Both", HEADER + whole)
    need(code == 0, f"both sources should have a bridge\n{log[:2000]}")
    bridge.refused("Swapped", whole + f'example : ReadsAs broken.graph "{model}" "{kind}" tcommit.program tcommit.constraints '
                   "tcommit.start := broken.reads\n", "Type mismatch")
    bridge.refused("Fixed", bridge.read("tcommit", model, "RMState"), "does not give RMState its atoms once")
    for name in ("plain", "named", "inner"):
        bridge.graph(name, HERE / f"controls/{name}.spock")
    code, log, _ = bridge.compile("Plain", HEADER + bridge.read("plain", "three", kind))
    need(code == 0, f"plain\n{log[:2000]}")
    bridge.refused("Named", bridge.read("named", "three", kind), "unknown name r1")
    bridge.refused("Inner", bridge.read("inner", "three", kind), "(kernel) application type mismatch")
    # Today's reader stops at 4,096 atoms, and this is why the claim is not about it.
    code, log, _ = bridge.compile("Limit", HEADER + f'''open Lean in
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
    need(code == 0, f"limit\n{log[:2000]}")
    print("observed today's reader refuses 4,097 atoms: binder budget", flush=True)


if __name__ == "__main__":
    main()

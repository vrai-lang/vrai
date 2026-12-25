"""Controls: a broken source of a target that counts has no symbolic proof, and a small model of it really fails.

    python3 -B mutants.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

For each mutant one place of the source is changed, and the hint of the target stays as it is.

- The writer must refuse and show a counterexample to induction. The kernel proves that its step is one of the
  model, from a state of the hint's invariant to one outside, and concludes that **no** certificate for the steps
  passes with this hint (`never`). That says nothing about the model, since the state need not be reachable.
- So a small model of the same source is searched, and the kernel replays the trace that the search proposes from
  a start to the failure. This one is a `SourceStatementV11.Claim` of a violation, and it is audited.
- The same small model of the source as it stands has no failure, so the change is what breaks it.

The starts of `binary_search` are proved by kind, one for each length of a sequence. The kernel refuses the certificate
without any one of them, and the whole one for a source that starts from sequences in any order.

`controls/queue.spock` puts any requests into the queue of `readers_writers`, so that one can wait twice and an
actor can wait with both kinds. What `waiting_to` gives then is proved for every such queue, without a list of
them, and two false statements about it reach a failure.
"""
import json
import os
import re
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
prove = runpy.run_path(str(HERE / "prove.py"))
v11 = prove["v11"]
LIMIT = 5000  # states of a small model
SECONDS = 300
# Target, label, text of the source, replacement, what a small model of it changes, the failure that it reaches
# (`false` is an invariant that is false, with its number).
SEARCH = "binary_search::five_values"
MUTANTS = [
    ("barriers::six", "the first gate opens for one process only", "gate_1: self.gate_1 + N,", "gate_1: self.gate_1 + 1,",
     "const N = 2;", "false"),
    ("barriers::six", "the second gate opens for one process too many", "gate_2: self.gate_2 + N,",
     "gate_2: self.gate_2 + N + 1,", "const N = 2;", "false"),
    ("readers_writers::three", "a writer does not wait for the readers", "require self.readers.is_empty();\n", "\n",
     "const NUM_ACTORS = 2;", "false"),
    (SEARCH, "the value is read at another place than the midpoint", "self.seq[mid - 1]", "self.seq[self.low - 1]",
     "const VALUES = {1, 2}; const MAX_SEQ_LEN = 3;", "false"),
    (SEARCH, "the lower end passes over an element", "low: mid + 1,", "low: mid + 2,",
     "const VALUES = {1, 2}; const MAX_SEQ_LEN = 3;", "false"),
]
# The same for the starts of `binary_search`: sequences in any order.
SORTED, ANY_ORDER = "v in VALUES if s[s.len() - 1] <= v}", "v in VALUES}"
QUEUE = "controls/queue.spock"
# A false statement about the queue, its invariant.
FALSE = [("a set has a request that waits twice two times", "unrepeated"), ("an actor waits with one kind only", "one_kind")]


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def certificate(paths: dict[str, Path], row: dict[str, str]) -> Path:
    """The hint of the source as it stands. `prove.py` has the proof."""
    model = prove["Model"](row, paths)
    model.hint()
    return model.dir / "cert.json"


def never(paths: dict[str, Path], row: dict[str, str], cert: Path, label: str, text: str) -> str:
    model = prove["Model"](row, paths)
    path, asked = row["hint"].split("::")
    model.source("graph", text)
    model.source("hint", text + (HERE / path).read_text())
    try:
        model.run("refused", ["graph.json", row["model"], "hint.json", asked, "none.json", *row["options"].split()], None)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{label}: the writer gave a certificate")
    found = model.diagnosis("none.json", [])
    need(found is not None and not (model.dir / "none.json").exists(), f"{label}: no diagnosis")
    cti = found["cti"]
    need(cti is not None and cti["successor"] is not None, f"{label}: {prove['said'](found)}")
    (model.dir / "cti.json").write_text(json.dumps(cti))
    (model.dir / "cert.json").write_bytes(cert.read_bytes())
    model.module("Never", f"""import SymInduct
import SymRead
import CanonicalQuote
{prove["HEADER"].replace(" SourceStatementV11", "")}
def context : Context := contextStub% "graph.json" "{row['model']}"
def hint : Hint := sym% "cert.json" "hint"
def source : V := sym% "cti.json" "state"
def target : V := sym% "cti.json" "successor"
def cells : List Sv := sym% "cti.json" "values"
def T : Tables := tables context.base.prog hint
def says (a : Table × Nat) (w : V) : Option Bool :=
  match eval (T a.1) budget [] (.call a.2 [.lit w]) with
  | .ok (.bool b) => some b
  | _ => none

theorem inside : context.lets none source = .ok true := kernel_rfl%
theorem all_say : (hint.preds.all fun a => match says a source with | some true => true | _ => false) = true := kernel_rfl%
theorem one_denies : (hint.preds.any fun a => match says a target with | some false => true | _ => false) = true :=
  kernel_rfl%
/-- The state is one of the invariant, and the step from it is one of the model. -/
theorem allowed : hint.Inv T source := by
  have sat := (nothing_valid (T := T) (ρ := fun _ => .int 0)).1
  refine ⟨⟨_, seats_sound (σ := cells) sat kernel_rfl%, fits_sound (σ := cells) (s := .val source) sat kernel_rfl%⟩,
    fun a m => ?_⟩
  have h := List.all_eq_true.mp all_say a m
  unfold says at h
  unfold Tests
  revert h
  cases eval (T a.1) budget [] (.call a.2 [.lit source]) with
  | ok v => cases v with
    | bool b => cases b <;> intro h <;> first | rfl | cases h
    | _ => nofun
  | _ => nofun
theorem taken : (match context.base.look source with | .ok (ws, none) => mem target ws | _ => true) = true := kernel_rfl%
theorem kept : context.lets (some source) target = .ok true := kernel_rfl%

/-- No certificate for the steps passes with this hint. -/
theorem never (t : StepCert) : stepCheck context hint t = false := by
  cases ok : stepCheck context hint t
  · rfl
  obtain ⟨ws, look, each⟩ := step_sound ok inside allowed
  have m := taken
  rw [look] at m
  rcases each target (mem_iff.mp m) with ⟨_, _, preds⟩ | ⟨out, _⟩
  · obtain ⟨a, m, h⟩ := List.any_eq_true.mp one_denies
    have yes : eval (T a.1) budget [] (.call a.2 [.lit target]) = .ok (.bool true) := preds a m
    simp only [says, yes] at h
    cases h
  · cases kept.symm.trans out
""")
    said = model.module("NeverAudit", 'import Never\nimport V11Audit\n#eval auditRoot ``never [``F0.V11.Sym.step_sound] "never"\n')
    need("AUDIT never" in said or "never:" in said, f"{label}: {said[-300:]}")
    return f"no certificate\t{prove['named'](row)}, {label}: {prove['said'](found)}"


def search(model, name: str) -> dict[str, list[str]]:
    """What the untrusted search says of a model, by key. It writes `cert.json`."""
    run = model.dir / "Run.lean"
    run.write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    done = subprocess.run([model.paths["lean"], "-j1", "--run", run.name, f"{name}.json", "replay", str(LIMIT)],
                          cwd=model.dir, capture_output=True, text=True, timeout=SECONDS,
                          env=dict(os.environ, LEAN_PATH=str(model.paths["build"] / "lib")))
    return {x.split("\t")[0]: x.split("\t")[1:] for x in done.stdout.splitlines()}


def named(model: str, change: str) -> str:
    return f"\nmodel replay {{\n    ..{model};\n    {change}\n}}\n"


def replay(paths: dict[str, Path], row: dict[str, str], label: str, clean: str, broken: str, kind: str) -> str:
    """The model `replay` of one text has no failure, and that of the other reaches one."""
    model = prove["Model"]({**row, "model": "replay"}, paths)
    model.source("clean", clean)
    found = search(model, "clean")
    need("safe" in found, f"{label}: the small model of the source as it stands: {found}")
    model.source("small", broken)
    found = search(model, "small")
    need("violation" in found and "constraints" not in found, f"{label}: the small model: {found}")
    left = found["scope"][0]
    failure = json.loads((model.dir / "cert.json").read_text())["failure"]
    need(failure[0] == kind, f"{label}: {failure}")
    model.module("Data", f"""import V11Cert
import CanonicalQuote
{v11["HEADER"]}
def graph : Surface.Graph := inputGraph% "small.json"
def model : String := "replay"
def scope : F0.Canonical.Coverage := {v11["coverage"](left)}
def program : Program := program% "small.json" "replay"
theorem bound : Bound graph model scope program := ⟨kernel_rfl%, kernel_rfl%⟩
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"

/-- The trace runs from a start, is clean until its last state, and fails there as stated. -/
theorem result : Violation graph model scope trace failure := violation bound kernel_rfl%
""")
    model.module("Claim", f"""import Data
import SourceStatementV11
{v11["HEADER"]}open SourceStatementV11
theorem claimed : Claim graph model ({v11["settings"](left)}) [] (pendingOf graph model) (.violation trace failure) :=
  claim (coverage := scope) kernel_rfl% (violationC_of_violation result)
""")
    said = model.module("ClaimAudit", """import Claim
import V11Audit
#eval auditRoot ``claimed [``F0.V11.readC, ``F0.V11.prepare, ``F0.V11.Program.look] "claimed"
""")
    audit = re.search(r"axioms .*", " ".join(said.split()))
    need(audit is not None, f"{label}: {said[-300:]}")
    return (f"violation\t{prove['named'](row)}, small, {label}: a trace of {found['violation'][0]} states "
            f"to {':'.join(map(str, failure))}, {audit[0]}")


def queue(paths: dict[str, Path]) -> list[str]:
    row = dict(entry="spock/specs/readers_writers.spock", adds=QUEUE, model="queue", exclusions="-", constraints="-",
               states="-", each="4", hint="-", options="seq=3 marks=40 piece=400")
    paths = {**paths, "out": paths["out"] / "queue"}
    paths["out"].mkdir()
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"queue: {record['detail']}")
    lines = [f"proved\treaders_writers::queue: the set of the actors in a queue with repeated requests, {record['cpu_s']} CPU s"]
    text = (prove["ROOT"] / row["entry"]).read_text() + (HERE / QUEUE).read_text()
    for label, name in FALSE:
        out = {**paths, "out": paths["out"] / name}
        out["out"].mkdir()
        lines.append(replay(out, row, label, text + named("queue", ""),
                            text + named("queue", f"invariants = [State::{name}];"), "false"))
    return lines


def starts(paths: dict[str, Path], row: dict[str, str], cert: Path) -> list[str]:
    """Each kind of start left out of the certificate in turn, then starts that the certificate is not about."""
    paths = {**paths, "out": paths["out"] / "starts"}
    paths["out"].mkdir()
    label, text = "the sequences are in any order", (prove["ROOT"] / row["entry"]).read_text()
    need(text.count(SORTED) == 1, f"{label}: the text to replace is not there once")
    broken = text.replace(SORTED, ANY_ORDER)
    model, asked = prove["Model"](row, paths), row["hint"].split("::")
    model.source("graph", text)
    model.source("broken", broken)
    model.source("hint", broken + (HERE / asked[0]).read_text())
    (model.dir / "cert.json").write_bytes(cert.read_bytes())
    tag, kids = json.loads(cert.read_text())["start"]
    need(tag == 9 and len(kids) > 1, "the start is not proved by kind")
    checks = "\n".join(f"theorem without{i} : passes context place (less {i}) = false := kernel_rfl%" for i in range(len(kids)))
    model.module("Kinds", f"""import SymInduct
import SymRead
import CanonicalQuote
{prove["HEADER"].replace(" SourceStatementV11", "")}
def context : Context := contextStub% "graph.json" "{row['model']}"
def place : Nat := initPlace% "graph.json" "{row['model']}"
def other : Context := contextStub% "broken.json" "{row['model']}"
def otherPlace : Nat := initPlace% "broken.json" "{row['model']}"
def hint : Hint := sym% "cert.json" "hint"
def frames : List Frame := sym% "cert.json" "startFrames"
def start : Cert Landing := sym% "cert.json" "start"
def subs : Subs Landing := sym% "cert.json" "startSubs"
def passes (c : Context) (i : Nat) (t : Cert Landing) : Bool := startRun c hint i frames t subs 0 subs.length 0 (longest subs)
def less (i : Nat) : Cert Landing := match start with | .cover kids => .cover (kids.eraseIdx i) | t => t

theorem whole : passes context place start = true := kernel_rfl%
{checks}
theorem unsorted : passes other otherPlace start = false := kernel_rfl%
""")
    try:
        model.run("refused", ["broken.json", row["model"], "hint.json", asked[1], "none.json", *row["options"].split()], None)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{label}: the writer gave a certificate")
    found = model.diagnosis("none.json", [])
    need(found is not None and found["phase"] == "start", f"{label}: {found and prove['said'](found)}")
    small = "const VALUES = {1, 2}; const MAX_SEQ_LEN = 2;"
    return [f"refused\t{prove['named'](row)}: the start without any one of its {len(kids)} kinds",
            f"refused\t{prove['named'](row)}, {label}: {prove['said'](found)}",
            replay(paths, row, f"{label}, {small.rstrip(';')}", text + named(row["model"], small),
                   broken + named(row["model"], small), "false")]


def mutant(paths: dict[str, Path], row: dict[str, str], cert: Path, i: int) -> list[str]:
    _, label, old, new, change, kind = MUTANTS[i]
    paths = {**paths, "out": paths["out"] / f"mutant{i}"}
    paths["out"].mkdir()
    clean = (prove["ROOT"] / row["entry"]).read_text()
    need(clean.count(old) == 1, f"{label}: the text to replace is not there once")
    text = clean.replace(old, new)
    return [never(paths, row, cert, label, text), replay(
        paths, row, f"{label}, {change.rstrip(';')}", clean + named(row["model"], change), text + named(row["model"], change), kind)]


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:6], strict=True)}
    paths["out"].mkdir(parents=True)
    wanted = set(sys.argv[6:]) or {m[0] for m in MUTANTS}
    rows = {prove["named"](r): r for r in v11["table"](HERE / "targets.tsv")}
    chosen = [i for i, m in enumerate(MUTANTS) if m[0] in wanted]
    need(wanted == {MUTANTS[i][0] for i in chosen}, "a target without mutants")
    with ThreadPoolExecutor(limited(4)) as pool:
        certs = dict(zip(sorted(wanted), pool.map(lambda x: certificate(paths, rows[x]), sorted(wanted))))
        jobs = [pool.submit(mutant, paths, rows[MUTANTS[i][0]], certs[MUTANTS[i][0]], i) for i in chosen]
        if "readers_writers::three" in wanted:
            jobs.append(pool.submit(queue, paths))
        if SEARCH in wanted:
            jobs.append(pool.submit(starts, paths, rows[SEARCH], certs[SEARCH]))
    failed = [str(e) for job in jobs if (e := job.exception())]
    if failed:
        raise SystemExit("\n\n".join(failed))
    lines = [line for job in jobs for line in job.result()]
    (paths["out"] / "mutants.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(chosen), "mutants refused and replayed,", len(lines), "checks")


if __name__ == "__main__":
    main()

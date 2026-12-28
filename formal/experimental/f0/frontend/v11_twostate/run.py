"""Prove hour_clock::live, its two temporal properties, and run the controls.

    python3 -B run.py BUILD OUT LEAN DUMP [sweep|family-sweep]

BUILD holds the library that ../v11_sym/build.py makes, and OUT must not exist yet. The run

- compiles the modules of this directory and the statement;
- exports hour_clock.spock, held to its pinned digests, three changed clocks and controls/steps.spock, and lets the
  untrusted search propose certificates. What it finds must be MODELS;
- compiles V11TwoTargets and V11TwoControls, where the kernel checks every certificate, lasso and claim, and audits every
  theorem there and in the modules below them;
- checks that the statement rests on no certificate, no quoting and no search, and that this check notices one.

With `sweep` it does something else: it reads every model of spock/specs and spock/examples that has properties, by one
rule and with no list of models, and has the kernel check each lasso and proof that the search proposes. It writes
sweep.tsv. With `family-sweep` it runs the same checks under the expanded fairness of V11Behavior.
Both are reports, with a row for each open question or checked result.

Nothing here is a claim of the CLI, which does not know this directory.
"""
import csv
import hashlib
import json
import os
import re
import runpy
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
sys.path.insert(0, str(FRONTEND / "v11_sym"))
import slots  # noqa: E402
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402

prove = runpy.run_path(str(FRONTEND / "v11_sym/prove.py"))
ROOT, PINS = prove["ROOT"], prove["PINS"]
STATEMENTS = FRONTEND / "statement_v11"
# In the order of their imports, with the namespace of their theorems. The library has the rest.
MODULES = {"V11Two": (HERE, "F0.V11"), "V11TwoFamily": (HERE, "F0.V11"),
           "V11TwoCert": (HERE, "F0.V11"),
           "TwoStatementV11": (STATEMENTS, "TwoStatementV11"), "V11TwoQuote": (HERE, ""), "V11TwoSearch": (HERE, "")}
CLOCK = "spock/specs/hour_clock.spock"
STEPS = "formal/experimental/f0/frontend/v11_twostate/controls/steps.spock"
TICK = "if self.hr != 12 { self.hr + 1 } else { 1 } }\n"
NEXT = "State { hr: " + TICK
# The graphs: a source and the texts to replace in it.
GRAPHS: dict[str, tuple[str, list[tuple[str, str]]]] = {
    "hour_clock": (CLOCK, []),
    # The clock goes from 5 to 7.
    "skip": (CLOCK, [(NEXT, "State { hr: if self.hr == 5 { 7 } else if self.hr != 12 { self.hr + 1 } else { 1 } }\n")]),
    # Every step skips an hour.
    "double": (CLOCK, [(NEXT, "State { hr: (self.hr + 1) % 12 + 1 }\n")]),
    "unfair": (CLOCK, [("    fairness = [weakly_fair(State::next)];\n", "")]),
    "steps": (STEPS, []),
    "families": (str((HERE / "controls/families.spock").relative_to(ROOT)), []),
}
# What the search says of each: the graph, the model, the certificate file, and whether it leaves the stutters out. A
# lasso is given by the number of its states and how it goes on.
MODELS = {
    ("hour_clock", "live", "hour_clock_live", False): "3.0 holds, 3.1 holds",
    ("skip", "live", "skip_live", False): "3.0 holds, 3.1 refuted",
    ("double", "live", "double_live", False): "3.0 refuted, 3.1 refuted",
    ("unfair", "live", "unfair_live", False): "2.0 refuted 1 stutters, 2.1 refuted 1 stutters",
    # A search that is wrong in one place. The kernel refuses its "proof" (stutterless_search_refused).
    ("unfair", "live", "stutterless", True): "2.0 holds",
    ("steps", "stopped", "steps_stopped", False):
        "2.0 holds, 2.1 refuted 1 stutters, 2.2 refuted, 2.3 refuted 1 stutters, 2.4 refuted 1 stutters, "
        "2.5 refuted 1 stutters, 2.6 holds, 2.7 refuted 2 stutters, 2.8 holds",
    ("steps", "negated", "steps_negated", False):
        "2.0 refuted 1 stutters, 2.1 refuted 1 stutters, 2.2 holds, 2.3 refuted 2 stutters",
    ("steps", "running", "steps_running", False):
        "3.0 holds, 3.1 holds, 3.2 refuted, 3.3 holds, 3.4 holds, 3.5 holds, 3.6 holds, 3.7 holds, 3.8 holds",
}
FAMILY_MODELS = {
    ("families", "recurrent", "recurrent", False): "3.0 holdsT, 3.1 holds, 3.2 holds",
    ("families", "intermittent", "intermittent", False): "3.0 refutedT, 3.1 holds, 3.2 refuted",
    ("families", "missing", "missing", False): "3.0 refutedT, 3.1 refuted, 3.2 refuted",
}
# The modules with theorems about models, each compiled beside the graphs and the certificates.
PROVED = {"V11TwoTargets": "F0.V11.TwoTargets", "V11TwoControls": "F0.V11.TwoControls"}
# What a theorem must go through.
NEEDS = {"F0.V11.FamilyControls.recurrent": ["F0.V11.readFamilyTwo", "F0.V11.provesTwo_sound"],
         "F0.V11.FamilyControls.intermittent": ["F0.V11.readFamilyTwo", "F0.V11.brokenTwo_sound"],
         "F0.V11.TwoTargets.live_holds": ["F0.V11.readTwo", "F0.V11.provesTwo", "F0.V11.holdsTwo"],
         "F0.V11.TwoTargets.live_claim": ["F0.V11.readTwo", "F0.V11.pairing", "TwoStatementV11.describes"],
         "F0.V11.TwoControls.skip_times_fails": ["F0.V11.readTwo", "F0.V11.brokenTwo"],
         "F0.V11.TwoControls.stutterless_proof_refused": ["F0.V11.provesTwo"]}
# The modules that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral", "V11Core",
           "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Refine", "V11Temporal",
           "V11FairRefine", "V11Two"]
SECONDS = 1800
Row = tuple[str, str, str]


class Lane:
    """The paths of one run, and the modules that every part of it shares."""

    def __init__(self, args: list[str], *, families: bool = False) -> None:
        self.families = families
        self.cases = FAMILY_MODELS if families else MODELS
        self.build, self.out, self.lean, self.dump = (Path(x).resolve() for x in args)
        self.lib = self.out / "lib"
        self.lib.mkdir(parents=True)

    def environment(self, d: Path) -> dict[str, str]:
        return dict(os.environ, LEAN_PATH=f"{d}:{self.lib}:{self.build / 'lib'}")

    def compile(self, d: Path, name: str, text: str, seconds: int = SECONDS) -> tuple[int, str]:
        """Compile a module in this directory. A timeout stops the run and is never a refusal."""
        (d / f"{name}.lean").write_text(text)
        with slots.LEAN:
            r = subprocess.run([self.lean, "-j1", f"-M{slots.MEMORY}", "-s262144", "-DwarningAsError=true", "-o",
                                f"{name}.olean", f"{name}.lean"], cwd=d, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, timeout=seconds, env=self.environment(d))
        (d / f"{name}.log").write_text(r.stdout)
        return r.returncode, r.stdout

    def library(self) -> None:
        for name, (place, _) in MODULES.items():
            started = time.monotonic()
            code, out = self.compile(self.lib, name, (place / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"{name} does not compile\n{out}")
            print(f"built\t{name}\t{time.monotonic() - started:.1f} s", flush=True)
        search = "searchTwo true" if self.families else "mainTwo"
        (self.lib / "Run.lean").write_text(f"import V11TwoSearch\ndef main := F0.V11.Search.{search}\n")

    def export(self, d: Path, entry: str, out: str, edits: list[tuple[str, str]]) -> None:
        """The graph of a source, held to its pin if it is one of the corpus, or of the source with these changes."""
        if not edits:
            graph = subprocess.run([self.dump, entry], cwd=ROOT, check=True, capture_output=True, timeout=60).stdout
            found = (hashlib.sha256((ROOT / entry).read_bytes()).hexdigest(),
                     hashlib.sha256(graph.splitlines()[0]).hexdigest())
            if entry.startswith("spock/") and found != (PINS[entry]["source_sha256"], PINS[entry]["graph_sha256"]):
                raise SystemExit(f"hash drift: {entry}")
            (d / out).write_bytes(graph)
            return
        text = (ROOT / entry).read_text()
        for old, new in edits:
            if text.count(old) != 1:
                raise SystemExit(f"{entry} has {text.count(old)} of {old!r}")
            text = text.replace(old, new)
        place = d / "src" / out
        (place / entry).parent.mkdir(parents=True)
        (place / entry).write_text(text)
        (d / out).write_bytes(subprocess.run([self.dump, entry], cwd=place, check=True, capture_output=True,
                                             timeout=60).stdout)

    def search(self, d: Path, graph: str, model: str, cert: str, stutterless: bool = False,
               seconds: int = 600, *, siblings: bool = False) -> tuple[dict[str, str], list[str]]:
        """What the search says of each property that is judged here, and every line that it printed."""
        args = [graph, model, "300", cert] + (["nostutter"] if stutterless else [])
        if siblings:
            args.append("siblings")
        r = subprocess.run([self.lean, "-j1", f"-M{slots.MEMORY}", "--run", self.lib / "Run.lean", *args], cwd=d,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=seconds,
                           env=self.environment(d))
        lines = r.stdout.strip().splitlines()
        said: dict[str, str] = {}
        for kind, *rest in (x.split("\t") for x in lines):
            if kind in ("holds", "holdsT", "refutedT", "undefined", "unclosed", "failed"):
                said[rest[0]] = kind
            elif kind == "refuted":
                said[rest[0]] = f"refuted {rest[1]} {rest[2]}"
        return said, lines

    def audit(self, d: Path, name: str, modules: list[str], roots: dict[str, list[str]]) -> list[Row]:
        """Every root rests on the three axioms, on no search and on what it needs."""
        text = "".join(f"import {m}\n" for m in [*modules, "V11Audit"])
        asks = {n: ", ".join(f"`{x}" for x in needs) for n, needs in roots.items()}
        code, out = self.compile(d, name, "import Lean.Elab.Command\n" + text + "".join(
            f'#eval auditRoot `{n} [{asks[n]}] "{n}"\n' for n in roots))
        # Lean breaks a long line of the report.
        seen = set(re.findall(r"AUDIT ([\w.']+): axioms \[[^\]]*\], legacy 0/0, search 0/0", " ".join(out.split())))
        return [(f"audit: {n}", "ok" if code == 0 and n in seen else "FAILED", "audited" if n in seen else out[:300])
                for n in roots]


def theorems(path: Path) -> list[str]:
    return re.findall(r"^theorem ([\w.]+)", path.read_text(), re.M)


def as_wanted(said: dict[str, str], want: str) -> bool:
    """`want` may leave out how long a lasso is."""
    wanted = dict(x.split(" ", 1) for x in want.split(", "))
    return said.keys() == wanted.keys() and all(
        said[k] == v or (v == "refuted" and said[k].startswith("refuted ")) for k, v in wanted.items())


def models(lane: Lane, d: Path) -> list[Row]:
    """The graphs and the certificates, in this directory."""
    d.mkdir()
    for name in sorted({case[0] for case in lane.cases}):
        entry, edits = GRAPHS[name]
        lane.export(d, entry, f"{name}.json", edits)

    def one(job: tuple[tuple[str, str, str, bool], str]) -> Row:
        (graph, model, cert, stutterless), want = job
        started = time.monotonic()
        said, lines = lane.search(d, f"{graph}.json", model, f"{cert}.cert.json", stutterless,
                                  siblings=lane.families)
        print(f"searched\t{cert}\t{time.monotonic() - started:.1f} s", flush=True)
        observed = ", ".join(f"{k} {v}" for k, v in said.items()) or " / ".join(lines)[:300]
        ok = as_wanted({k: v for k, v in said.items() if k in want}, want) if stutterless else as_wanted(said, want)
        return f"search: {cert}", "ok" if ok else "FAILED", observed

    with ThreadPoolExecutor(limited(4)) as pool:
        return list(pool.map(one, lane.cases.items()))


def proofs(lane: Lane, d: Path, module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the graphs and certificates, and audit every theorem in it."""
    path = HERE / f"{module}.lean"
    started = time.monotonic()
    code, out = lane.compile(d, module, path.read_text())
    if code:
        return [(f"theorems of {module}", "FAILED", out[:3000])]
    print(f"built\t{module}\t{time.monotonic() - started:.1f} s", flush=True)
    return lane.audit(d, f"{module}Audit", [module],
                      {f"{space}.{n}": NEEDS.get(f"{space}.{n}", []) for n in theorems(path)})


def soundness(lane: Lane) -> list[Row]:
    """Audit every theorem of the modules below, whatever model it is applied to."""
    d = lane.out / "soundness"
    d.mkdir()
    rows = []
    for name, (place, space) in MODULES.items():
        if space:
            rows += lane.audit(d, f"{name}Audit", [name], {f"{space}.{n}": [] for n in theorems(place / f"{name}.lean")})
    return rows


def statement(lane: Lane) -> list[Row]:
    d = lane.out / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lane.compile(d, name, f"""import TwoStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", out[:600] or "clean")]
    for module in ("V11TemporalCert", "V11TwoCert", "V11TwoQuote", "V11TwoSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if seen else "FAILED", "noticed" if seen else out[:300]))
    lane.compile(d, "Search", "import V11TwoSearch\ntheorem root : 1 = 1 := rfl\n")
    lane.audit(d, "SearchAudit", ["Search"], {"root": []})
    seen = "search or second reader under root" in " ".join((d / "SearchAudit.log").read_text().split())
    rows.append(("audit: search import", "ok" if seen else "FAILED", "noticed" if seen else "not noticed"))
    return rows


SWEEP_HEADER = """import V11TwoQuote
import CanonicalQuote
namespace F0.V11.Sweep
set_option Elab.async false
set_option maxRecDepth 65536
"""


def family_proof(source: str, at: str, proof: str, count: int) -> str:
    """Bound the memory of one reduction by checking one conjunct at a time in the same module.
    The count controls where to split. The kernel checks the remaining suffix too.
    """
    lines = [
        f"def place : Occurrence := {at}",
        "theorem found : (c.at_ place).isSome = true := kernel_rfl%",
        "def question : JudgedTwo := (c.at_ place).get found",
        f"def ps : List Proof := {proof}",
        "theorem answers : all.every (c.answered question) = true := kernel_rfl%",
        "theorem closed : closes c.temporal all (waysFirst ps) = true := kernel_rfl%",
    ]
    for i in range(count):
        lines.append(f"theorem part{i} : c.parts question ((question.form.conjuncts.drop {i}).take 1) "
                     f"((ps.drop {i}).take 1) = true := kernel_rfl%")
    lines.append(f"theorem remainder : c.parts question (question.form.conjuncts.drop {count}) "
                 f"(ps.drop {count}) = true := kernel_rfl%")
    # Give the lists and offsets explicitly. Inferring them can force the elaborator
    # to normalize the entire concrete certificate before the kernel sees the proof.
    step = "@TwoContext.parts_step c question question.form.conjuncts ps"
    assembled = "".join(f"{step} {i} part{i} (" for i in range(count)) + "remainder" + ")" * count
    lines += [
        "theorem parts : c.parts question question.form.conjuncts ps = true :=",
        f"  @TwoContext.parts_zero c question question.form.conjuncts ps ({assembled})",
        "theorem checked : provesTwo c place all ps = true :=",
        "  @provesTwo_of_parts c place all ps question kernel_rfl% answers closed parts",
        f"theorem result : FamilyTwoHolds {source} place :=",
        "  ⟨c, bound, provesTwo_sound (reached_mem starts body) checked⟩",
    ]
    return "\n".join(lines) + "\n"


def swept(lane: Lane, top: Path, entry: str, model: str, *, siblings: bool = False) -> list[list[str]]:
    """One model of the corpus, by the same steps for each: read, search, and let the kernel check."""
    d = top / re.sub(r"\W", "_", f"{entry}_{model}")
    d.mkdir()
    name = f"{entry}::{model}"
    try:
        graph = subprocess.run([lane.dump, entry], cwd=ROOT, capture_output=True, timeout=60)
        if graph.returncode:
            return [[name, "", "no graph"]]
        (d / "g.json").write_bytes(graph.stdout)
        said, lines = lane.search(d, "g.json", model, "c.cert.json", seconds=90, siblings=siblings)
    except subprocess.TimeoutExpired:
        return [[name, "", "inconclusive: search budget"]]
    return checked_rows(lane, d, name, model, said, lines, family=lane.families)


def checked_rows(lane: Lane, d: Path, name: str, model: str, said: dict[str, str], lines: list[str],
                 *, family: bool) -> list[list[str]]:
    """Check each occurrence against the reader that selected it, including a family's state siblings."""
    if not model.isidentifier():
        raise ValueError("invalid model name")
    paired = [x.split("\t")[1] for x in lines if x.startswith("paired\t")]
    if not paired:
        # What becomes of each property in the older reader, why it is not read here, and why a model was refused.
        why = [" ".join(x.split("\t")) for x in lines]
        return [[name, "", ("nothing judged here: " + " / ".join(why))[:2000]]]
    siblings = [x.split("\t")[1] for x in lines if x.startswith("sibling\t")] if family else []
    rows = []
    for k in paired + siblings:
        if not re.fullmatch(r"[0-9]+\.[0-9]+", k):
            raise ValueError("invalid occurrence")
        found = said.get(k)
        if found is None:
            rows.append([name, k, ("inconclusive: " + " / ".join(x for x in lines if x.startswith("older")))[:200]])
            continue
        word = found.split()[0]
        state = k in siblings
        if word not in (("holdsT", "refutedT") if state else ("holds", "refuted")):
            rows.append([name, k, f"open: the search says {found}"])
            continue
        at = "⟨" + k.replace(".", ", ") + "⟩"
        source = f'(inputGraph% "g.json") "{model}"'
        proof = f'proofs% "c.cert.json" "{k}"'
        lasso = f'lasso% "c.cert.json" "{k}"'
        reader = "familyTwo" if family else "two"
        head = SWEEP_HEADER + f'def c : TwoContext := {reader}% "g.json" "{model}"\n'
        if family:
            head += f'theorem bound : readFamilyTwo {source} = .ok c := kernel_rfl%\n'
        else:
            head += f'theorem bound : BoundTwo {source} c.base.scope c := ⟨kernel_rfl%, rfl⟩\n'
        if word == "refutedT":
            body = (f'def witness : Loop V := {lasso}\n'
                    f'theorem result : readFamilyTwo {source} = .ok c ∧ '
                    f'∃ j ∈ c.temporal.judged, j.at_ = {at} ∧ c.temporal.Refutes j witness.run := by\n'
                    f'  have h : brokenT c.temporal {at} witness = true := kernel_rfl%\n'
                    '  unfold brokenT at h\n'
                    '  split at h\n'
                    '  · rename_i j e\n'
                    '    obtain ⟨mem, pos⟩ := TemporalContext.at_some e\n'
                    '    exact ⟨bound, j, mem, pos, TemporalContext.refutes_sound h⟩\n'
                    '  · cases h\n')
        elif word == "refuted":
            if family:
                body = (f'theorem result : FamilyTwoRefuted {source} {at} ({lasso}) := '
                        '⟨c, bound, brokenTwo_sound kernel_rfl%⟩\n')
            else:
                body = f'theorem result : ViolationTwo {source} c.base.scope {at} ({lasso}) := violationTwo bound kernel_rfl%\n'
        else:
            body = ('def all : Tree := tree% "c.cert.json"\n'
                    'theorem starts : c.base.starts.all all.has = true := kernel_rfl%\n'
                    'theorem body : clean c.base all all = true := kernel_rfl%\n')
            if state:
                body += (f'theorem result : readFamilyTwo {source} = .ok c ∧ '
                         f'∃ j ∈ c.temporal.judged, j.at_ = {at} ∧ c.temporal.Holds j :=\n'
                         f'  ⟨bound, proves_sound (p := proof% "c.cert.json" "{k}") '
                         '(reached_mem starts body) kernel_rfl%⟩\n')
            elif family:
                count = len(json.loads((d / "c.cert.json").read_text())["properties"][k]["proofs"])
                body += family_proof(source, at, proof, count)
            else:
                body += (f'theorem result : ∃ j ∈ c.judged, j.at_ = {at} ∧ c.Holds j :=\n'
                         f'  provesTwo_sound (ps := {proof}) (reached_mem starts body) kernel_rfl%\n')
        module = "Check" + k.replace(".", "_")
        try:
            code, out = lane.compile(d, module, head + body + "end F0.V11.Sweep\n", seconds=240)
        except subprocess.TimeoutExpired:
            rows.append([name, k, f"inconclusive: kernel budget, the search says {found}"])
            continue
        if code:
            rows.append([name, k, f"open: the kernel check does not pass, the search says {found}: {out[:300]}"])
            continue
        needs = ["F0.V11.readFamilyTwo", "F0.V11.provesTwo_sound" if word == "holds" else "F0.V11.brokenTwo_sound"]
        if state:
            needs = ["F0.V11.readFamilyTwo", "F0.V11.proves_sound" if word == "holdsT"
                     else "F0.V11.TemporalContext.refutes_sound"]
        audit = lane.audit(d, f"{module}Audit", [module], {"F0.V11.Sweep.result": needs if family else []})[0]
        rows.append([name, k, (f"{found}, checked" if audit[1] == "ok" else f"FAILED audit of {found}")])
    return [[*r[:2], r[2].replace("\n", " ")] for r in rows]


def sweep(lane: Lane) -> None:
    jobs = []
    for folder in ("spock/specs", "spock/examples"):
        for path in sorted((ROOT / folder).rglob("*.spock")):
            text = path.read_text()
            if "properties" not in text:
                continue
            for model, body in re.findall(r"^model\s+(\w+)[^{]*\{(.*?)^\}", text, re.M | re.S):
                if re.search(r"^\s*properties\s*=", body, re.M):
                    jobs.append((str(path.relative_to(ROOT)), model))
    d = lane.out / "sweep"
    d.mkdir()
    print(f"sweep of {len(jobs)} models", flush=True)
    with (lane.out / "sweep.tsv").open("w") as f, ThreadPoolExecutor(limited(4)) as pool:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["model", "property", "result"])
        for done in as_completed([pool.submit(swept, lane, d, *job) for job in jobs]):
            rows = done.result()
            writer.writerows(rows)
            f.flush()
            for row in rows:
                print(*row, sep="\t", flush=True)


def report(lane: Lane, rows: list[Row]) -> None:
    with (lane.out / "twostate.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["check", "result", "observed"])
        writer.writerows(rows)
    for row in rows:
        print(*row, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} checks of twostate pass")
    raise SystemExit(bool(bad))


def main() -> None:
    lane = Lane(sys.argv[1:5], families=sys.argv[5:] == ["family-sweep"])
    lane.library()
    if lane.families or sys.argv[5:] == ["sweep"]:
        sweep(lane)
        return
    d = lane.out / "models"
    rows = models(lane, d)
    rows += [row for name, space in PROVED.items() for row in proofs(lane, d, name, space)]
    rows += soundness(lane) + statement(lane)
    report(lane, rows)


if __name__ == "__main__":
    main()

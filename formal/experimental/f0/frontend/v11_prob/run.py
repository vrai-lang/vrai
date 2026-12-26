"""Prove the questions about chances: 5 models of the corpus with 8 questions, and those of controls/.

    python3 -B run.py BUILD OUT LEAN DUMP

BUILD holds the library that ../v11_sym/build.py makes, and OUT must not exist yet. The run

- compiles the modules of ../v11_past and ../v11_branch, those of this directory and the statement;
- exports the sources, holds each of the corpus to its pinned digest, and lets the untrusted search propose a certificate for
  each model. What it finds must be MODELS;
- compiles the modules of PROVED, where the kernel checks every certificate and claim, and audits every theorem there and in
  the modules below them;
- checks that the statement rests on no certificate, no quoting and no search, and that this check notices one.

The theorems here are written out for each model, so nothing in this run counts as automatic coverage. What the CLI decides from
the source alone is in ../cli, and its controls are the groups `chances*` of ../cli/exercise.py.
"""
import hashlib
import runpy
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
sys.path.append(str(FRONTEND))
from worker_limit import limited  # noqa: E402

branch = runpy.run_path(str(FRONTEND / "v11_branch/run.py"))
Row, ROOT, PINS, STATEMENTS = branch["Row"], branch["ROOT"], branch["PINS"], branch["STATEMENTS"]
theorems, report = branch["theorems"], branch["report"]
# In the order of their imports, with the namespace of their theorems. ../v11_branch audits its own.
MODULES = {**{name: (place, "") for name, (place, _) in branch["MODULES"].items()},
           "V11Chance": (HERE, "F0.V11"), "V11ChanceCert": (HERE, "F0.V11"),
           "V11Prob": (HERE, "F0.V11"), "V11ProbCert": (HERE, "F0.V11"),
           "ProbStatementV11": (STATEMENTS, "ProbStatementV11"),
           "V11ProbQuote": (HERE, ""), "V11ProbHelp": (HERE, ""), "V11ProbSearch": (HERE, "")}
CONTROLS = "formal/experimental/f0/frontend/v11_prob/controls"
PLACES = {"retry_delivery": "spock/examples", "retrying_delivery": "spock/specs", "chances": CONTROLS, "refused": CONTROLS}
THREE = "2.0 chances holds, 2.1 chances holds, 2.2 chances holds"
# What the search says of each model.
MODELS = {
    ("retry_delivery", "fair_coin"): "3.0 chances holds",
    ("retry_delivery", "scheduler_can_refuse"): "3.0 chances refuted",
    ("retrying_delivery", "retry"): "4.0 chances holds, 4.1 chances holds",
    ("retrying_delivery", "may_park"): "4.0 chances holds, 4.1 chances refuted",
    ("retrying_delivery", "may_lose"): "4.0 chances holds, 4.1 chances refuted",
    ("chances", "one_draw"): THREE,
    ("chances", "other_forms"): "2.0 chances holds, 2.1 chances holds",
    ("chances", "two_arms_surely"): "2.0 chances refuted",
    ("chances", "two_arms_all"): "2.0 chances refuted",
    ("chances", "two_arms_some"): "2.0 chances holds",
    ("chances", "same_outcome_twice"): THREE,
    ("chances", "turns"): THREE,
    ("chances", "may_trap"): "2.0 chances holds, 2.1 chances holds",
    ("chances", "may_trap_surely"): "2.0 chances refuted",
    ("chances", "goal_before_trap"): THREE,
    ("chances", "nothing_to_draw"): THREE,
    ("chances", "already_there"): THREE,
    ("chances", "one_bad_start"): "2.0 chances refuted",
    ("chances", "never_there"): "2.0 chances refuted",
    # The engine refuses these, and here they stay open.
    ("refused", "picks"): "2.0 open",
    ("refused", "nothing_random"): "2.0 open",
    ("refused", "picks_beside_a_draw"): "2.0 open",
    ("refused", "draws_under_a_condition"): "2.0 open",
    ("refused", "draws_at_the_start"): "2.0 open",
    ("refused", "mixed_kinds"): "2.0 open, 2.1 selected",
    ("refused", "negated"): "2.0 open",
    ("refused", "constrained"): "2.0 constrained",
    ("refused", "fair"): "2.0 open",
}
# The modules with theorems about models, each compiled beside the graphs and the certificates.
PROVED = {"V11ProbTargets": "F0.V11.ProbTargets", "V11ProbControls": "F0.V11.ProbControls"}
# What a theorem of those modules must go through, by the end of its name.
NEEDS = {"_bound": ["F0.V11.readD"], "_safe": ["F0.V11.readD", "F0.V11.closedP"],
         "_holds": ["F0.V11.readD", "F0.V11.provesD", "F0.V11.closedP"],
         "_fails": ["F0.V11.readD", "F0.V11.failsD", "F0.V11.closedP"],
         "_claim": ["F0.V11.readD", "F0.V11.questions", "ProbStatementV11.describes"]}
# The modules that give the claim its meaning.
MEANING = [*branch["MEANING"], "V11Chance", "V11Prob"]


class Lane(branch["Lane"]):
    """The paths of one run, and the modules that every part of it shares."""

    def library(self) -> None:
        for name, (place, _) in MODULES.items():
            started = time.monotonic()
            code, out = self.compile(self.lib, name, (place / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"{name} does not compile\n{out}")
            print(f"built\t{name}\t{time.monotonic() - started:.1f} s", flush=True)
        (self.lib / "Run.lean").write_text("import V11ProbSearch\ndef main := F0.V11.Search.mainD\n")

    def export(self, d: Path, file: str, out: str, edits: list[tuple[str, str]] | None = None) -> None:
        """The graph of a source, held to its pin if it is one of the corpus, or of the source with these changes."""
        entry = f"{PLACES[file]}/{file}.spock"
        text = (ROOT / entry).read_text()
        for old, new in edits or []:
            if text.count(old) != 1:
                raise SystemExit(f"{entry} has {text.count(old)} of {old!r}")
            text = text.replace(old, new)
        source = d / f"{out}.src" / entry
        source.parent.mkdir(parents=True)
        source.write_text(text)
        graph = subprocess.run([self.dump, entry], cwd=d / f"{out}.src", check=True, capture_output=True, timeout=60).stdout
        if edits is None and entry.startswith("spock/"):
            found = (hashlib.sha256(text.encode()).hexdigest(), hashlib.sha256(graph.splitlines()[0]).hexdigest())
            if found != (PINS[entry]["source_sha256"], PINS[entry]["graph_sha256"]):
                raise SystemExit(f"hash drift: {entry}")
        (d / out).write_bytes(graph)


def models(lane: Lane, d: Path) -> list[Row]:
    """The graphs and a certificate for each model, in this directory."""
    d.mkdir()
    for file in PLACES:
        lane.export(d, file, f"{file}.json")

    def one(job: tuple[tuple[str, str], str]) -> Row:
        (file, model), want = job
        said = lane.search(d, f"{file}.json", model, f"{file}_{model}.cert.json")
        return f"{file}::{model}", "ok" if said == want else "FAILED", said

    with ThreadPoolExecutor(limited(4)) as pool:
        return list(pool.map(one, MODELS.items()))


def proofs(lane: Lane, d: Path, module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the graphs and certificates, and audit every theorem in it."""
    path = HERE / f"{module}.lean"
    started = time.monotonic()
    code, out = lane.compile(d, module, path.read_text())
    if code:
        return [(f"theorems of {module}", "FAILED", out[:2000])]
    print(f"built\t{module}\t{time.monotonic() - started:.1f} s", flush=True)
    needs = {n: next((x for end, x in NEEDS.items() if n.endswith(end)), []) for n in theorems(path)}
    return lane.audit(d, f"{module}Audit", [module], {f"{space}.{n}": x for n, x in needs.items()})


def soundness(lane: Lane) -> list[Row]:
    """Audit every theorem of the modules below, whatever model it is applied to."""
    d = lane.out / "soundness"
    d.mkdir()
    return [row for name, (place, space) in MODULES.items() if space for row in
            lane.audit(d, f"{name}Audit", [name], {f"{space}.{n}": [] for n in theorems(place / f"{name}.lean")})]


def statement(lane: Lane) -> list[Row]:
    d = lane.out / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lane.compile(d, name, f"""import ProbStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", out[:300] or "clean")]
    for module in ("V11BranchCert", "V11ChanceCert", "V11ProbCert", "V11ProbQuote", "V11ProbSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if seen else "FAILED", "noticed" if seen else out[:300]))
    lane.compile(d, "Search", "import V11ProbSearch\ntheorem root : 1 = 1 := rfl\n")
    found = lane.audit(d, "SearchAudit", ["Search"], {"root": []})[0]
    seen = "search or second reader under root: 0 constants" in " ".join((d / "SearchAudit.log").read_text().split())
    rows.append(("audit: search import", "ok" if found[1] == "FAILED" and seen else "FAILED",
                 "noticed" if seen else found[2]))
    return rows


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    d = lane.out / "models"
    rows = models(lane, d)
    rows += [row for name, space in PROVED.items() for row in proofs(lane, d, name, space)]
    rows += soundness(lane) + statement(lane)
    for name in PROVED:
        shutil.copy(HERE / f"{name}.lean", lane.out)
    report(lane, rows, "prob")


if __name__ == "__main__":
    main()

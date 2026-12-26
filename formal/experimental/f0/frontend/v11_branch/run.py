"""Prove the properties of branching time: 8 models of the corpus, and 28 of controls/ for each operator, for nesting and for bounds.

    python3 -B run.py BUILD OUT LEAN DUMP

BUILD holds the library that ../v11_sym/build.py makes, and OUT must not exist yet. The run

- compiles the modules of ../v11_past, those of this directory and the statement;
- exports the sources, holds each of the corpus to its pinned digest, and lets the untrusted search propose a certificate for
  each model. What it finds must be MODELS;
- compiles the modules of PROVED, where the kernel checks every certificate and claim, and audits every theorem there and in
  the modules below them;
- checks that the statement rests on no certificate, no quoting and no search, and that this check notices one.

The CLI proves the same models by itself (`branching` in ../cli/exercise.py). Nothing here is a claim of it.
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

past = runpy.run_path(str(FRONTEND / "v11_past/run.py"))
Row, ROOT, PINS, STATEMENTS = past["Row"], past["ROOT"], past["PINS"], past["STATEMENTS"]
theorems, report = past["theorems"], past["report"]
# In the order of their imports, with the namespace of their theorems. ../v11_past audits its own.
MODULES = {**{name: (place, "") for name, (place, _) in past["MODULES"].items()},
           "V11Branch": (HERE, "F0.V11"), "V11BranchCert": (HERE, "F0.V11"),
           "BranchStatementV11": (STATEMENTS, "BranchStatementV11"),
           "V11BranchQuote": (HERE, ""), "V11BranchHelp": (HERE, ""), "V11BranchSearch": (HERE, "")}
CONTROLS = "formal/experimental/f0/frontend/v11_branch/controls"
PLACES = {"recovery_routes": "spock/examples", "fair_recovery": "spock/specs", "recovery_choices": "spock/specs",
          "reset_cause": "spock/examples", "plain": CONTROLS, "mixed": CONTROLS, "nested": CONTROLS, "bounded": CONTROLS}
# What the search says of each model. A path and a run are given by how many states they have.
MODELS = {
    ("recovery_routes", "can_wait_forever"): "2.0 branching holds",
    ("recovery_routes", "recovery_not_inevitable"): "2.0 branching refuted run 2",
    ("fair_recovery", "ordinary"): "3.0 branching holds",
    ("recovery_choices", "may_retry_forever"): "3.0 branching refuted run 2",
    ("recovery_routes", "every_site_recoverable"): "2.0 branching holds",
    ("reset_cause", "same_open_reader"): "3.0 branching holds",
    ("recovery_choices", "recoverable"): "3.0 branching holds, 3.1 branching holds",
    ("recovery_choices", "no_rollback"): "3.0 branching refuted path 1, 3.1 branching holds",
    ("plain", "open_road"): ", ".join(f"5.{i} branching holds" for i in range(9)),
    ("plain", "not_possible"): "5.0 branching refuted start",
    ("plain", "not_always"): "5.0 branching refuted path 3",
    ("plain", "not_inevitable"): "5.0 branching refuted run 2",
    ("plain", "not_next"): "5.0 branching refuted start",
    ("plain", "not_both"): "5.0 branching refuted start",
    ("plain", "no_ring"): "5.0 branching holds",
    ("plain", "no_way_to_stay"): "5.0 branching refuted start",
    ("plain", "dead_end"): "5.0 branching refuted run 2",
    ("plain", "dead_end_stays"): "5.0 branching holds",
    ("plain", "two_starts"): "5.0 branching holds, 5.1 branching holds",
    ("plain", "one_start_fails"): "5.0 branching refuted start",
    ("plain", "no_other_town"): "5.0 branching refuted start",
    ("nested", "nested"): ", ".join(f"2.{i} branching holds" for i in range(8)),
    ("nested", "no_way_back"): "2.0 branching refuted path 2",
    ("nested", "not_in_the_end"): "2.0 branching refuted run 2",
    ("nested", "not_every_way"): "2.0 branching refuted path 1",
    ("nested", "not_after_two"): "2.0 branching refuted start",
    ("bounded", "bounded"): ", ".join(f"3.{i} branching holds" for i in range(8)),
    ("bounded", "too_soon"): "3.0 branching refuted start",
    ("bounded", "not_away_for_two"): "3.0 branching refuted path 3",
    ("bounded", "round_for_five"): "3.0 branching refuted run 2",
    ("bounded", "straight"): "3.0 branching holds",
    ("bounded", "too_slow"): "3.0 branching refuted path 2",
    ("bounded", "ends_in_town"): "3.0 branching refuted run 3",
    # The older readers judge some of these.
    ("mixed", "all_three"): "3.0 holds, 3.1 past holds, 3.2 branching holds",
    ("mixed", "last_fails"): "3.0 holds, 3.1 branching refuted run 3",
    ("mixed", "one_open"): "3.0 holds, 3.1 branching holds, 3.2 open",
}
# The modules with theorems about models, each compiled beside the graphs and the certificates.
PROVED = {"V11BranchTargets": "F0.V11.BranchTargets", "V11BranchPlain": "F0.V11.BranchPlain",
          "V11BranchNested": "F0.V11.BranchNested",
          "V11BranchBounded": "F0.V11.BranchBounded"}
# What a theorem of those modules must go through, by the end of its name.
NEEDS = {"_bound": ["F0.V11.readW"], "_holds": ["F0.V11.readW", "F0.V11.provesW", "F0.V11.closedP"],
         "_fails": ["F0.V11.readW", "F0.V11.failsW", "F0.V11.closedP"],
         "_claim": ["F0.V11.readW", "F0.V11.branched", "BranchStatementV11.describes"]}
# The modules that give the claim its meaning.
MEANING = [*past["MEANING"], "V11Branch"]


class Lane(past["Lane"]):
    """The paths of one run, and the modules that every part of it shares."""

    def library(self) -> None:
        for name, (place, _) in MODULES.items():
            started = time.monotonic()
            code, out = self.compile(self.lib, name, (place / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"{name} does not compile\n{out}")
            print(f"built\t{name}\t{time.monotonic() - started:.1f} s", flush=True)
        (self.lib / "Run.lean").write_text("import V11BranchSearch\ndef main := F0.V11.Search.mainW\n")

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

    def search(self, d: Path, graph: str, model: str, cert: str) -> str:
        """What the search says of the model, as in MODELS. A property with no meaning here is given as open."""
        r = subprocess.run([self.lean, "-j1", "--run", self.lib / "Run.lean", graph, model, "300", cert], cwd=d,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600,
                           env=self.environment(d))
        kinds: dict[str, str] = {}
        said: dict[str, str] = {}
        for kind, *rest in (x.split("\t") for x in r.stdout.strip().splitlines()):
            if kind == "property":
                said[rest[0]] = "open" if rest[1] == "unsupported" else rest[1]
            elif kind == "judged":
                kinds[rest[0]] = rest[1]
            elif kind in ("holds", "undefined", "refuted"):
                said[rest[0]] = " ".join([kind, *rest[1:]])
            elif kind != "states":
                raise SystemExit(f"the search says {kind} {rest} of {model}")
        return ", ".join(" ".join(x for x in (k, kinds.get(k), said[k]) if x) for k in said)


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
    ends = NEEDS if module in PROVED else {}
    needs = {n: next((x for end, x in ends.items() if n.endswith(end)), []) for n in theorems(path)}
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
        return lane.compile(d, name, f"""import BranchStatementV11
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
    for module in ("V11PastCert", "V11BranchCert", "V11BranchQuote", "V11BranchSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if seen else "FAILED", "noticed" if seen else out[:300]))
    lane.compile(d, "Search", "import V11BranchSearch\ntheorem root : 1 = 1 := rfl\n")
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
    report(lane, rows, "branch")


if __name__ == "__main__":
    main()

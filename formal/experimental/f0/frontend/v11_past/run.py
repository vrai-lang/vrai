"""Prove the properties of the past and the deadlines of the corpus: 11 models with 14 requests, each by a list of states.

    python3 -B run.py BUILD OUT LEAN DUMP

BUILD holds the library that ../v11_sym/build.py makes, and OUT must not exist yet. The run

- compiles the modules of this directory and the statement;
- exports the four sources, holds each to its pinned digest, and lets the untrusted search propose a certificate for each
  model. What it finds must be MODELS. controls/mixed.spock has models with properties of the older kind as well, and
  controls/previous.spock has `previously` and `weak_previously`;
- compiles the modules of PROVED, where the kernel checks every certificate and claim, and audits every theorem
  there and in the modules below them;
- checks that the statement rests on no certificate, no quoting and no search, and that this check notices one.

The CLI proves the same models by itself (`past` in ../cli/exercise.py). Nothing here is a claim of it.
"""
import csv
import hashlib
import os
import re
import runpy
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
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
# In the order of their imports, with the namespace of their theorems. The build has no TemporalStatementV11.
MODULES = {"V11Past": (HERE, "F0.V11"), "V11PastCert": (HERE, "F0.V11"),
           "TemporalStatementV11": (STATEMENTS, ""), "PastStatementV11": (STATEMENTS, "PastStatementV11"),
           "V11PastQuote": (HERE, ""), "V11TemporalSearch": (FRONTEND / "v11", ""), "V11PastSearch": (HERE, "")}
PLACES = {"lease_deadline": "spock/examples", "signed_release": "spock/examples", "history_idioms": "spock/specs",
          "shipping_history": "spock/specs", "mixed": "formal/experimental/f0/frontend/v11_past/controls",
          "previous": "formal/experimental/f0/frontend/v11_past/controls"}
# What the search says of each model. A lasso is given by the states of its trace and the place where the property fails.
MODELS = {
    ("lease_deadline", "two_changes"): "2.0 within 2 holds",
    ("lease_deadline", "one_change"): "2.0 within 1 refuted 4 at 1",
    ("signed_release", "reviewed_release"): "3.0 past holds",
    ("signed_release", "unsigned_release"): "3.0 past refuted 3 at 2",
    ("shipping_history", "signed_orders"): "3.0 past holds",
    ("shipping_history", "missing_signoff"): "3.0 past refuted 3 at 2",
    ("history_idioms", "clean_native"): "11.0 past holds, 11.1 past holds, 11.2 past holds, 11.3 past holds",
    ("history_idioms", "unhold_ship_native"): "11.0 past holds",
    ("history_idioms", "skip_native"): "11.0 past refuted 3 at 2",
    ("history_idioms", "revise_ready_native"): "11.0 past refuted 5 at 4",
    ("history_idioms", "ship_held_native"): "11.0 past refuted 5 at 4",
    # The first property of each is one that TemporalStatementV11 judges.
    ("mixed", "kept"): "5.0 holds, 5.1 past holds, 5.2 within 2 holds",
    ("mixed", "fast"): "5.0 holds, 5.1 past refuted 3 at 2, 5.2 within 2 holds",
    ("mixed", "late"): "5.0 holds, 5.1 within 1 refuted 4 at 1, 5.2 past holds",
    ("mixed", "recalled"): "5.0 refuted 4 older, 5.1 past holds, 5.2 within 2 holds",
    # `previously` and `weak_previously`, which no model of the corpus has.
    ("previous", "first_strong"): "2.0 past refuted 1 at 0",
    ("previous", "first_weak"): "2.0 past holds",
    ("previous", "stutter_strong"): "2.0 past refuted 4 at 3",
    ("previous", "stutter_weak"): "2.0 past refuted 4 at 3",
    ("previous", "stutter_distinct"): "2.0 past holds",
    ("previous", "steady"): "2.0 past holds, 2.1 past holds, 2.2 past holds, 2.3 past holds, 2.4 past holds",
}
# The modules with theorems about models, each compiled beside the graphs and the certificates.
PROVED = {"V11PastTargets": "F0.V11.PastTargets", "V11PastMixed": "F0.V11.PastMixed", "V11PastPrevious": "F0.V11.PastPrevious"}
# What a theorem of those modules must go through, by the end of its name.
NEEDS = {"_with_older": ["F0.V11.readP", "F0.V11.provesP", "F0.V11.holdsP", "F0.V11.proves", "F0.V11.holdsT"],
         "_bound": ["F0.V11.readP"], "_holds": ["F0.V11.readP", "F0.V11.provesP", "F0.V11.closedP"],
         "_fails": ["F0.V11.readP", "F0.V11.brokenP"],
         "_claim": ["F0.V11.readP", "F0.V11.timely", "PastStatementV11.describes"]}
# The modules that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral", "V11Core",
           "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Refine", "V11Temporal", "V11Past"]
SECONDS = 1800
Row = tuple[str, str, str]


class Lane:
    """The paths of one run, and the modules that every part of it shares."""

    def __init__(self, args: list[str]) -> None:
        self.build, self.out, self.lean, self.dump = (Path(x).resolve() for x in args)
        self.lib = self.out / "lib"
        self.lib.mkdir(parents=True)

    def environment(self, d: Path) -> dict[str, str]:
        return dict(os.environ, LEAN_PATH=f"{d}:{self.lib}:{self.build / 'lib'}")

    def compile(self, d: Path, name: str, text: str) -> tuple[int, str]:
        """Compile a module in this directory. A timeout stops the run and is never a refusal."""
        (d / f"{name}.lean").write_text(text)
        with slots.LEAN:
            r = subprocess.run([self.lean, "-j1", f"-M{slots.MEMORY}", "-s262144", "-DwarningAsError=true", "-o",
                                f"{name}.olean", f"{name}.lean"], cwd=d, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, timeout=SECONDS, env=self.environment(d))
        (d / f"{name}.log").write_text(r.stdout)
        return r.returncode, r.stdout

    def library(self) -> None:
        for name, (place, _) in MODULES.items():
            started = time.monotonic()
            code, out = self.compile(self.lib, name, (place / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"{name} does not compile\n{out}")
            print(f"built\t{name}\t{time.monotonic() - started:.1f} s", flush=True)
        (self.lib / "Run.lean").write_text("import V11PastSearch\ndef main := F0.V11.Search.mainP\n")

    def export(self, d: Path, file: str, out: str, edits: list[tuple[str, str]] | None = None) -> None:
        """The graph of a source, held to its pin if it is one of the corpus, or of the source with these changes."""
        entry = f"{PLACES[file]}/{file}.spock"
        if edits is None:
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
        (d / "src" / entry).parent.mkdir(parents=True)
        (d / "src" / entry).write_text(text)
        (d / out).write_bytes(subprocess.run([self.dump, entry], cwd=d / "src", check=True, capture_output=True,
                                             timeout=60).stdout)

    def search(self, d: Path, graph: str, model: str, cert: str) -> str:
        """What the search says of the model, as in MODELS. A property with no meaning here is given as open."""
        r = subprocess.run([self.lean, "-j1", "--run", self.lib / "Run.lean", graph, model, "300", cert], cwd=d,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600,
                           env=self.environment(d))
        listed: list[str] = []
        kinds: dict[str, str] = {}
        said: dict[str, str] = {}
        for kind, *rest in (x.split("\t") for x in r.stdout.strip().splitlines()):
            if kind == "property":
                listed.append(rest[0])
                said[rest[0]] = "open" if rest[1] == "unsupported" else rest[1]
            elif kind == "timed":
                kinds[rest[0]] = rest[1]
            elif kind in ("holds", "undefined"):
                said[rest[0]] = kind
            elif kind == "refuted":
                said[rest[0]] = f"refuted {rest[1]} {' '.join(rest[2].split()[:2])}"
            elif kind != "states":
                raise SystemExit(f"the search says {kind} {rest} of {model}")
        return ", ".join(" ".join(x for x in (k, kinds.get(k), said[k]) if x) for k in listed)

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
        return lane.compile(d, name, f"""import PastStatementV11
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
    for module in ("V11TemporalCert", "V11PastCert", "V11PastQuote", "V11PastSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if seen else "FAILED", "noticed" if seen else out[:300]))
    lane.compile(d, "Search", "import V11PastSearch\ntheorem root : 1 = 1 := rfl\n")
    found = lane.audit(d, "SearchAudit", ["Search"], {"root": []})[0]
    seen = "search or second reader under root: 0 constants" in " ".join((d / "SearchAudit.log").read_text().split())
    rows.append(("audit: search import", "ok" if found[1] == "FAILED" and seen else "FAILED",
                 "noticed" if seen else found[2]))
    return rows


def report(lane: Lane, rows: list[Row], what: str) -> None:
    with (lane.out / f"{what}.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["check", "result", "observed"])
        writer.writerows(rows)
    for row in rows:
        print(*row, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} checks of {what} pass")
    raise SystemExit(bool(bad))


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    d = lane.out / "models"
    rows = models(lane, d)
    rows += [row for name, space in PROVED.items() for row in proofs(lane, d, name, space)]
    rows += soundness(lane) + statement(lane)
    for name in PROVED:
        shutil.copy(HERE / f"{name}.lean", lane.out)
    report(lane, rows, "past")


if __name__ == "__main__":
    main()

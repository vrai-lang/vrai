"""Prove what a constraint does to each kind of property, on the models of controls/confined.spock.

    python3 -B run.py BUILD OUT LEAN DUMP

BUILD holds the library that ../v11_sym/build.py makes, or one of the CLI, and OUT must not exist yet. The run

- compiles the modules of this directory and the statement;
- exports the source and lets the untrusted search propose what each model has. What it finds must be MODELS;
- compiles V11ConfinedTargets and V11ConfinedControls, where the kernel checks every certificate and claim and refuses the
  changed ones, and audits every theorem there and in the modules below them;
- checks that the statement rests on no certificate, no quoting and no search, and that this check notices one.

The CLI proves the same models by itself (`confined` in ../cli/exercise.py). Nothing here is a claim of it.
"""
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATEMENTS = HERE.parent / "statement_v11"
past = runpy.run_path(str(HERE.parent / "v11_past/run.py"))
Row = tuple[str, str, str]
CONTROLS = "formal/experimental/f0/frontend/v11_confined/controls/confined.spock"
# In the order of their imports, with the namespace of their theorems.
MODULES = {"V11Confined": (HERE, "F0.V11"), "V11ConfinedCert": (HERE, "F0.V11"),
           "ConfinedStatementV11": (STATEMENTS, "ConfinedStatementV11"), "V11ConfinedQuote": (HERE, ""),
           "V11ConfinedSearch": (HERE, ""), "V11ConfinedFast": (HERE, "F0.V11")}
PROVED = {"V11ConfinedTargets": "F0.V11.ConfinedTargets", "V11ConfinedControls": "F0.V11.ConfinedControls"}
# What the search says of each model: every property, with its parts and what was found.
MODELS = {
    "exits": "3.0 invariant broken 2",
    "stutters": "3.0 live refuted 1 stutters",
    "unfair": "3.0 live unclosed",
    "unfair_state": "3.0 invariant unclosed",
    "known": "3.0 invariant holds, 3.1 initial holds, 3.2 live holds",
    "starts": "3.0 initial broken 1, 3.1 invariant broken 1",
    "starts_live": "3.0 live holds",
    "undefined": "3.0 invariant undefined",
    "circles": "4.0 live holds, 4.1 live holds, 4.2 invariant,live holds, 4.3 live holds",
    "circles_out": "4.0 invariant broken 4, 4.1 step broken 4",
    "circles_unfair": "4.0 live refuted 1 stutters",
    "barred": "3.0 step holds, 3.1 live refuted 3 stutters, 3.2 step broken 4",
    "alone": "4.0 live refuted 1 stutters",
    "unsupported": "4.0 open, 4.1 live holds",
    "empty": "3.0 invariant no start satisfies the constraints",
    "free": "3.0 open",
}
# What a theorem about a model must go through, by the end of its name.
NEEDS = {"_bound": ["F0.V11.readQ"], "_broken": ["F0.V11.violationQ"], "_refuted": ["F0.V11.lassoQ"],
         "_holds": ["F0.V11.holdsQ", "F0.V11.provesQ"], "_claim": ["F0.V11.readQ", "ConfinedStatementV11.describes"]}
# The modules that give the claim its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral", "V11Core", "V11Elab",
           "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Refine", "V11Temporal", "V11FairRefine",
           "V11Behavior", "V11Confined"]


class Lane(past["Lane"]):
    """The paths of one run, with the modules of this directory instead of those of ../v11_past."""

    def library(self) -> None:
        for name, (place, _) in MODULES.items():
            code, out = self.compile(self.lib, name, (place / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"{name} does not compile\n{out}")
            print(f"built\t{name}", flush=True)
        (self.lib / "Run.lean").write_text("import V11ConfinedSearch\ndef main := F0.V11.Search.mainQ\n")

    def search(self, d: Path, model: str) -> str:
        """What the search says of the model, as in MODELS."""
        r = subprocess.run([self.lean, "-j1", "--run", self.lib / "Run.lean", "confined.json", model, "300",
                            f"confined_{model}.cert.json"], cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                           timeout=600, env=self.environment(d))
        parts: dict[str, str] = {}
        said: dict[str, str] = {}
        older = ""
        for kind, *rest in (line.split("\t") for line in r.stdout.strip().splitlines()):
            if kind == "property":
                selected = rest[1].startswith("selected ")
                parts[rest[0]] = f" {rest[1].removeprefix('selected ')}" if selected else ""
                said[rest[0]] = "" if selected else "open"
            elif kind in ("holds", "broken", "refuted", "undefined", "unclosed"):
                said[rest[0]] = " ".join([kind, *rest[1:]])
            elif kind == "older":
                older = rest[0].removeprefix("gap ")
            elif kind != "states":
                raise SystemExit(f"the search says {kind} {rest} of {model}")
        return ", ".join(f"{k}{parts[k]} {said[k] or older}" for k in said)


def models(lane: Lane, d: Path) -> list[Row]:
    """The graph and a certificate for each model, in this directory."""
    d.mkdir()
    (d / "confined.json").write_bytes(subprocess.run([lane.dump, CONTROLS], cwd=past["ROOT"], check=True, capture_output=True,
                                                     timeout=60).stdout)
    rows = []
    for model, want in MODELS.items():
        said = lane.search(d, model)
        rows.append((model, "ok" if said == want else "FAILED", said))
    return rows


def proofs(lane: Lane, d: Path, module: str) -> list[Row]:
    """Compile a file of theorems beside the graph and the certificates, and audit every theorem in it."""
    path = HERE / f"{module}.lean"
    code, out = lane.compile(d, module, path.read_text())
    if code:
        return [(f"theorems of {module}", "FAILED", out[:2000])]
    ends = NEEDS if module == "V11ConfinedTargets" else {}
    needs = {n: next((x for end, x in ends.items() if n.endswith(end)), []) for n in past["theorems"](path)}
    return lane.audit(d, f"{module}Audit", [module], {f"{PROVED[module]}.{n}": x for n, x in needs.items()})


def soundness(lane: Lane) -> list[Row]:
    """Audit every theorem of the modules below, whatever model it is applied to."""
    import re

    d = lane.out / "soundness"
    d.mkdir()
    # The scanner keeps dotted theorem names but does not track namespace blocks.
    nested = {("V11ConfinedCert", "no_self"): "Recurrence.no_self",
              ("V11ConfinedCert", "quiet"): "Recurrence.quiet",
              ("V11ConfinedCert", "sound"): "StabilityQ.sound",
              ("V11ConfinedFast", "rest_halves"): "SuffixQ.rest_halves"}
    rows = []
    for name, (place, space) in MODULES.items():
        if not space:
            continue
        roots = [f"{space}.{nested.get((name, n), n)}" for n in past["theorems"](place / f"{name}.lean")]
        if len(set(roots)) != len(roots):
            raise SystemExit(f"{name}: duplicate audit root")
        if name == "V11ConfinedCert" and len(roots) != 32:
            raise SystemExit(f"{name}: expected 32 audit roots, found {len(roots)}")
        audit = f"{name}Audit"
        group = lane.audit(d, audit, [name], {root: [] for root in roots})
        # Lane.audit uses a set of markers. Check multiplicity in the original
        # log as well, without replacing its exit and dependency checks.
        if all(status == "ok" for _, status, _ in group):
            log = (d / f"{audit}.log").read_text()
            seen = re.findall(r"AUDIT ([\w.']+): axioms ", " ".join(log.split()))
            if sorted(seen) != sorted(roots) or [label for label, _, _ in group] != [f"audit: {r}" for r in roots]:
                raise SystemExit(f"{name}: missing, duplicate or unexpected audit root")
        rows.extend(group)
    return rows


def statement(lane: Lane) -> list[Row]:
    d = lane.out / "statement"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lane.compile(d, name, f"""import ConfinedStatementV11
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
    for module in ("V11ConfinedCert", "V11ConfinedQuote", "V11ConfinedSearch", "V11ConfinedFast"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if seen else "FAILED", "noticed" if seen else out[:300]))
    return rows


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    d = lane.out / "models"
    rows = models(lane, d)
    rows += [row for name in PROVED for row in proofs(lane, d, name)]
    rows += soundness(lane) + statement(lane)
    past["report"](lane, rows, "confined")


if __name__ == "__main__":
    main()

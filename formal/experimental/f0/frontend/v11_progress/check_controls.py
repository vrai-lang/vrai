"""Controls of the checker: the properties that hold are proved, and those that do not have no proof at all.

    python3 -B check_controls.py BUILD OUT LEAN DUMP WRITER

Each file of controls/ has one model that holds, and four that are broken in one place: the fairness is missing, a step raises
the rank, a step leaves the region, or the fair action is not always enabled. All five get the same proposal.

- The model that holds is proved and audited, to the claim that is Full.
- For a broken one the writer must stop at the obligation that is broken. That alone would only say that the writer found
  nothing. So the kernel also checks a fair behavior on which the property is false, from the source that was broken, and
  proves that no claim of `ProgressStatementV11` exists for it: no certificate passes, from this writer or another.
- Beside the proofs that pass, the same certificates must not pass for another rank, clause, region or claim.

The proposals are test inputs, and no result here counts as coverage.
"""
import json
import re
import runpy
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
check = runpy.run_path(str(HERE / "check.py"))
Progress, Refused, HEADER = check["Progress"], check["Refused"], check["prove"]["HEADER"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
P = "F0.V11.Progress"
# The file, and what the proof of its states leaves out.
FAMILIES = {"countdown": "properties@3,fairness@4", "handoff": "properties@3,fairness@4", "drain": "properties@4,fairness@5",
            "queue": "properties@3,fairness@4"}
# What the writer says of each broken model. The clause that is not always enabled is the second one in handoff.
BROKEN = {
    "unfair": "enabled: the helper names no clause",
    "raising": "kept: a step raises the rank",
    "escaping": "kept: a step leaves the region",
    "blocked": "enabled: the action of clause",
}
MISMATCH = "(kernel) application type mismatch"


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def row(file: str, model: str) -> dict[str, str]:
    return dict(entry=f"formal/experimental/f0/frontend/v11_progress/controls/{file}.spock", adds="-", model=model,
                exclusions=FAMILIES[file], constraints="-", states="-", hint="-", options="-", each="8",
                proposal=f"controls/{file}.json", functions="-")


def place(paths: dict[str, Path], name: str) -> dict[str, Path]:
    out = paths["out"] / name
    out.mkdir()
    return {**paths, "out": out}


def holds(paths: dict[str, Path], file: str) -> Any:
    model = Progress(row(file, "holds"), place(paths, f"holds_{file}"))
    model.prove()
    need("ProgressStatementV11.Claim graph model (.Full)" in (model.dir / "Settled.lean").read_text(), f"{file}: not Full")
    return model


def refuted(paths: dict[str, Path], file: str, name: str) -> str:
    """The writer stops where the model is broken, and the kernel proves that the property has no proof."""
    label = f"{file}::{name}"
    model = Progress(row(file, name), place(paths, f"{name}_{file}"))
    try:
        model.hint()
    except Refused as e:
        said = str(e)
    else:
        raise SystemExit(f"{label}: the writer gave a certificate")
    need(BROKEN[name] in said, f"{label}: expected {BROKEN[name]!r}, got {said}")
    return f"no proof\t{label}: {said}; {disproved(model, label)}"


def disproved(model: Any, label: str) -> str:
    """The kernel checks a fair behavior on which the one property of the model is false, and that the model has no claim."""
    name = model.row["model"]
    (model.dir / "Search.lean").write_text(
        f'import V11TemporalSearch\n#eval F0.V11.Search.mainT ["graph.json", "{name}", "5000", "loop.json"]\n')
    model.run("Search", ["Search.lean"], 4096)
    found = json.loads((model.dir / "loop.json").read_text())["properties"]
    need(len(found) == 1 and "lasso" in next(iter(found.values())), f"{label}: the search finds {found}")
    key, at = next(iter(found)), f'"graph.json" "{name}"'
    axioms = model.module("Refuted", f"""import CanonicalQuote
import V11TemporalQuote
import ProgressProve
import ProgressStatementV11
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{name}"
def context : TemporalContext := temporal% {at}
def wanted : JudgedT := property% {at} 0
def loop : Loop V := lasso% "loop.json" "{key}"
/-- A fair behavior of the model on which the property is false. -/
theorem breaks : context.Refutes wanted loop.run := TemporalContext.refutes_sound kernel_rfl%
theorem no_claim : ∀ scope ks ps rs pending asked fs,
    ¬ ProgressStatementV11.Claim graph model scope ks ps rs pending asked fs :=
  ({P}.withheld (c := context.refined.steps.context) (f := context.fairness) (js := [wanted]) (j := wanted)
    (scope := context.base.scope) ⟨kernel_rfl%, rfl⟩ kernel_rfl% (List.mem_singleton.mpr rfl)
    breaks.behaves breaks.fair breaks.fails).1
#print axioms no_claim
""")
    used = re.search(r"'no_claim' depends on axioms: \[(.*?)\]", axioms, re.S)
    need(used is not None and {x.strip() for x in used[1].split(",")} <= AXIOMS, f"{label}: {axioms}")
    states = next(iter(found.values()))["lasso"]["states"]
    return f"a fair behavior of {len(states)} states breaks the property"


def rejected(model: Any, i: int, label: str, text: str) -> str:
    try:
        model.module(f"Bad{i}", text)
    except RuntimeError:
        said = (model.dir / f"Bad{i}.log").read_text()
        need(MISMATCH in said, f"{label}: {said}")
        return f"rejected\t{label}"
    raise SystemExit(f"{label}: it compiles")


def forged(model: Any) -> list[str]:
    """The certificates of handoff must pass for nothing else. Each piece passed as it was."""
    def piece(name: str, old: str, new: str) -> str:
        text = (model.dir / f"{name}.lean").read_text()
        need(old in text, f"{name}: no {old}")
        return text.replace(old, new)

    measure = "duty0x0.goal measure0x0"
    first, second = model.clauses()
    claim = model.statement_of().format("")
    whole = f"import Settled\n{HEADER}\ntheorem same : ProgressStatementV11.describes {claim} scope = true := kernel_rfl%\n"
    need(claim.count(second) == 1, claim)
    model.module("Same", whole)  # as it is, the claim passes
    return [rejected(model, i, label, text) for i, (label, text) in enumerate([
        ("a constant in the place of the rank does not fall",
         piece("Fall0x0x0p0", measure, "duty0x0.goal { measure0x0 with rank := measure0x0.region }")),
        ("the helper in the place of the rank does not fall",
         piece("Fall0x0x0p0", measure, "duty0x0.goal { measure0x0 with rank := measure0x0.helper }")),
        ("the rank in the place of the helper names no clause",
         piece("Rest0x0p0", measure, "duty0x0.goal { measure0x0 with helper := measure0x0.rank }")),
        ("the steps of one clause are not those of the other", piece("Fall0x0x0p0", first, second)),
        ("the start is not at the goal", piece("Entry0x0p0", "(some measure0x0.region)", "none")),
        ("a property has no duty that it does not ask for",
         f"import Data\n{HEADER}\ntheorem bad : {P}.dutiesOf wanted0.form = some [{{ duty0x0 with goal := .not duty0x0.goal }}] := kernel_rfl%\n"),
        ("the claim names every clause of the fairness", whole.replace(f", {second}", "")),
        ("the claim says that a clause is weak", whole.replace(second, second.replace("false", "true"))),
    ])]


def main() -> None:
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], sys.argv[1:], strict=True)}
    check["library"](paths, [*check["GOALS"], "V11TemporalSearch"])  # the search finds the behaviors that break a property
    with ThreadPoolExecutor(3) as pool:
        proved = dict(zip(FAMILIES, pool.map(lambda f: holds(paths, f), FAMILIES)))
        broken = list(pool.map(lambda x: refuted(paths, *x), [(f, b) for f in FAMILIES for b in BROKEN]))
    for file, model in proved.items():
        print(f"proved\t{file}::holds, Full\n{(model.dir / 'SettledAudit.log').read_text().strip()}")
    done = broken + forged(proved["handoff"])
    print("\n".join(done))
    print(len(proved) + len(done), "controls of the checker passed")


if __name__ == "__main__":
    main()

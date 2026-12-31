"""Controls of the checker: the properties that hold are proved, and those that do not have no proof at all.

    python3 -B check_controls.py BUILD OUT LEAN DUMP WRITER

Each file of controls/ has one model that holds, and four that are broken in one place: the fairness is missing, a step raises
the rank, a step leaves the region, or the fair action is not always enabled. All five get the same proposal.

- The model that holds is proved and audited, to the claim that is Full.
- For a broken one the writer must stop at the obligation that is broken. That alone would only say that the writer found
  nothing. So the kernel also checks a fair behavior on which the property is false, from the source that was broken, and
  proves that no claim of `ProgressStatementV11` exists for it: no certificate passes, from this writer or another.
- Beside the proofs that pass, the same certificates must not pass for another rank, clause, region or claim.
- controls/stepped.spock has step properties. If a step breaks one of them, the source has no claim, although its rank still falls.
  Without that step property it has one. The proof of the steps must not pass for other step properties than its own.

The proposals are test inputs, and no result here counts as coverage.
"""
import json
import re
import runpy
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
check = runpy.run_path(str(HERE / "check.py"))
Progress, Refused, HEADER = check["Progress"], check["Refused"], check["prove"]["HEADER"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
P = "F0.V11.Progress"
# The file, and what the proof of its states leaves out.
FAMILIES = {"countdown": "properties@3,fairness@4", "handoff": "properties@3,fairness@4", "drain": "properties@4,fairness@5",
            "queue": "properties@3,fairness@4"}
STEPPED = {"stepped": "properties@4,fairness@5"}  # its step properties are entry 3, which the proof covers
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
                exclusions=(FAMILIES | STEPPED)[file], constraints="-", states="-", hint="-",
                options="edges=3" if file in STEPPED else "-", each="8",
                proposal=f"controls/{file}.json", functions="-")


def place(paths: dict[str, Path], name: str) -> dict[str, Path]:
    out = paths["out"] / name
    out.mkdir()
    return {**paths, "out": out}


def holds(paths: dict[str, Path], file: str, name: str = "holds") -> Any:
    model = Progress(row(file, name), place(paths, f"{name}_{file}"))
    model.prove()
    need("ProgressStatementV11.Claim graph model (.Full)" in (model.dir / "Settled.lean").read_text(), f"{file}::{name}: not Full")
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
    standard(axioms, label)
    states = next(iter(found.values()))["lasso"]["states"]
    return f"a fair behavior of {len(states)} states breaks the property"


def unstepped(paths: dict[str, Path]) -> str:
    """A step property that a step breaks leaves no claim. The kernel replays the step, which goes from a start."""
    label = "stepped::broken"
    model = Progress(row("stepped", "broken"), place(paths, "broken_stepped"))
    try:
        model.hint()
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{label}: the writer gave a certificate")
    found = json.loads((model.dir / "cert.json.failure").read_text())
    need(found["phase"] == "edges" and "keeps_tag" in found["obligation"] and found["cti"] is not None, f"{label}: {found}")
    (model.dir / "cti.json").write_text(json.dumps(found["cti"]))
    axioms = model.module("Unstepped", f"""import V11StepQuote
import CanonicalQuote
import ProgressProve
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "broken"
def judge : StepContext := steps% "graph.json" "broken"
def source : V := sym% "cti.json" "state"
def target : V := sym% "cti.json" "successor"
theorem second : judge.setting.map (·.names) = some ["counts_down", "keeps_tag"] := kernel_rfl%
/-- A step of the model from a start, on which the second step property is false. -/
theorem breaks : ViolationS graph model judge.context.base.scope [target, source] (.stepPropertyFalse 1) :=
  F0.V11.violationS ⟨kernel_rfl%, rfl⟩ kernel_rfl%
theorem no_claim : ∀ scope ks ps rs pending asked fs,
    ¬ ProgressStatementV11.Claim graph model scope ks ps rs pending asked fs := fun _ _ _ _ _ _ _ h =>
  let ⟨_, _, _, _, holds⟩ := ProgressStatementV11.claim_safe h
  exclusiveR_step holds breaks
#print axioms no_claim
""")
    standard(axioms, label)
    return f"no proof\t{label}: {found['obligation']}; a step from a start breaks it"


def standard(said: str, label: str) -> None:
    used = re.search(r"'no_claim' depends on axioms: \[(.*?)\]", said, re.S)
    need(used is not None and {x.strip() for x in used[1].split(",")} <= AXIOMS, f"{label}: {said}")


def other_steps(model: Any, kept: Any) -> list[str]:
    """The claim names the step properties of the source, in their order. `kept` and `broken` have the same steps, and one of them breaks
    `keeps_tag`: the certificate of `kept` passes for `counts_down` and must not pass for `keeps_tag`."""
    listed = '["counts_down", "keeps_tag"]'
    claim = model.statement_of().format("")
    whole = f"import Settled\n{HEADER}\ntheorem same : ProgressStatementV11.describes {claim} scope = true := kernel_rfl%\n"
    need(claim.count(listed) == 1, claim)
    model.module("Same", whole)
    settled, proof = (model.dir / "Settled.lean").read_text(), model.safety()
    need(proof in settled, "no proof of the steps in the claim")
    options, model.row["options"] = model.row["options"], "-"
    without = settled.replace(proof, model.safety())
    model.row["options"] = options
    # The certificate of `kept`, for one step property of `broken` on the table that has both.
    shutil.copy(kept.dir / "graph.json", kept.dir / "other.json")
    piece, about = (kept.dir / "Edge0.lean").read_text(), "context hint judged.properties edges"
    need(about in piece, "no piece about the steps")
    piece = piece.replace("theorem", 'def other : Judged := judged% "other.json" "broken"\ntheorem', 1)
    one = lambda which: piece.replace(about, f"context {{ hint with steps := other.table.prog }} ({which}) edges")
    kept.module("Same", one("other.properties.take 1"))
    return [rejected(*x) for x in [
        (model, 0, "the claim leaves out a step property", whole.replace(listed, '["counts_down"]')),
        (model, 1, "the claim names one step property twice", whole.replace(listed, '["counts_down", "counts_down"]')),
        (model, 2, "the claim names the step properties in another order", whole.replace(listed, '["keeps_tag", "counts_down"]')),
        (model, 3, "the claim says that there are no step properties", re.sub(r"\(some ⟨3, .*?\]⟩\)", "none", whole)),
        (model, 4, "without a proof of the steps, the source does not pass for one that has no step properties", without),
        (kept, 5, "the proof for one step property is none for another", one("other.properties.drop 1")),
    ]]


def rejected(model: Any, i: int, label: str, text: str) -> str:
    try:
        model.module(f"Bad{i}", text)
    except RuntimeError:
        said = (model.dir / f"Bad{i}.log").read_text()
        need(MISMATCH in said, f"{label}: {said}")
        return f"rejected\t{label}"
    raise SystemExit(f"{label}: it compiles")


def shared_predicates(paths: dict[str, Path]) -> str:
    """An intact invariant must stay on the same table across all progress tasks."""
    target, = check["rows"](["consensus::live"])
    model = Progress(target, place(paths, "shared_predicates"))
    model.hint()
    model.data()
    goal = "example : Progress.hinted context hint = true := kernel_rfl%"
    model.module("Shared", f"import Data\nopen F0.V11 F0.V11.Sym\n{goal}\n")
    # Keep every function number, changing only the table. This must also
    # fail if the fixture ever stops exercising a retained predicate.
    wrong = """import Data
open F0.V11 F0.V11.Sym
def moved : Hint := { hint with preds := hint.preds.map fun p => (.model, p.2) }
example : Progress.hinted context moved = true := kernel_rfl%
"""
    return rejected(model, 0, "an invariant on the changing model table", wrong)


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
    check["library"](paths, [*check["GOALS"], "V11TemporalSearch", "V11StepQuote"])  # the search finds the behaviors that break a property
    with ThreadPoolExecutor(limited(3)) as pool:
        proved = dict(zip(FAMILIES, pool.map(lambda f: holds(paths, f), FAMILIES)))
        broken = list(pool.map(lambda x: refuted(paths, *x), [(f, b) for f in FAMILIES for b in BROKEN]))
        stepped = list(pool.map(lambda name: holds(paths, "stepped", name), ("holds", "kept")))
        broken.append(unstepped(paths))
    for model in (*proved.values(), *stepped):
        print(f"proved\t{model.dir.name}, Full\n{(model.dir / 'SettledAudit.log').read_text().strip()}")
    done = broken + forged(proved["handoff"]) + other_steps(*stepped) + [shared_predicates(paths)]
    print("\n".join(done))
    print(len(proved) + len(stepped) + len(done), "controls of the checker passed")


if __name__ == "__main__":
    main()

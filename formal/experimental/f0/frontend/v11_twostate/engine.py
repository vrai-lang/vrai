"""Compare what run.py expects of Lean with what the Rust engine says, on the same sources.

    python3 -B engine.py OUT SPOCK

SPOCK is the spock binary, and OUT must not exist yet. For each model of run.py the engine checks one property at a time,
since it stops at the first that fails: the model is rewritten to list that property alone. run.py has Lean's answers and
fails if Lean says otherwise, so a difference here is one between the two. What the engine says is observed evidence and
never a verdict.
"""
import json
import re
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
run = runpy.run_path(str(HERE / "run.py"))
ROOT, GRAPHS, MODELS = run["ROOT"], run["GRAPHS"], run["MODELS"]
OUT, SPOCK = (Path(x).resolve() for x in sys.argv[1:3])
# The engine's word for each of Lean's.
ENGINE = {"holds": "ok", "refuted": "property"}


def source(graph: str) -> str:
    entry, edits = GRAPHS[graph]
    text = (ROOT / entry).read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{entry} has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    return text


def block(text: str, model: str) -> tuple[re.Match[str], list[str]]:
    """The `properties` setting of a model, and its entries."""
    start = re.search(rf"^model {model} \{{$", text, re.M)
    found = start and re.compile(r"properties = \[(.*?)\];", re.S).search(text, start.end())
    if not found:
        raise SystemExit(f"no properties of {model}")
    return found, [x.strip() for x in found[1].split(",") if x.strip()]


def engine(graph: str, model: str, index: int) -> tuple[str, str]:
    """What the engine says of one property: the kind of the outcome, and the lasso or the error."""
    text = source(graph)
    found, names = block(text, model)
    d = OUT / f"{graph}_{model}_{index}"
    d.mkdir()
    (d / "m.spock").write_text(f"{text[:found.start()]}properties = [{names[index]}];{text[found.end():]}")
    r = subprocess.run([SPOCK, "check", "m.spock", "--model", model, "--json", "--no-cache"], cwd=d,
                       capture_output=True, text=True, timeout=120)
    reports = [json.loads(x) for x in r.stdout.splitlines() if x.startswith("{")]
    if len(reports) != 1:
        return "no report", " ".join((r.stdout + r.stderr).split())[:200]
    report = reports[0]
    kind = report["outcome"]["kind"]
    detail = f"{len(report['trace'])} back {report['back_to']}" if "back_to" in report else ""
    return kind, detail or ("" if kind == "ok" else json.dumps(report["outcome"])[:200])


def main() -> None:
    OUT.mkdir()
    bad = total = 0
    for (graph, model, _, stutterless), want in MODELS.items():
        if stutterless:
            continue
        said = [x.split(" ", 1) for x in want.split(", ")]
        _, names = block(source(graph), model)
        if len(names) != len(said):
            raise SystemExit(f"{graph}::{model} has {len(names)} properties and {len(said)} answers")
        for index, ((key, lean), name) in enumerate(zip(said, names)):
            kind, detail = engine(graph, model, index)
            same = kind == ENGINE[lean.split()[0]]
            total, bad = total + 1, bad + (not same)
            print(f"{'same' if same else 'DIFFERS'}\t{graph}::{model} {key} {name}\tLean: {lean}\tengine: {kind} {detail}",
                  flush=True)
    # The forms that Lean leaves open. Whatever the engine says of them, no claim of Lean is about them.
    for index, name in enumerate(block(source("steps"), "unread")[1]):
        print("open\tsteps::unread {}\tengine: {} {}".format(name, *engine("steps", "unread", index)), flush=True)
    print(f"{total - bad} of {total} properties agree")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()

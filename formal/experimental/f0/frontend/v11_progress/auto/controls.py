"""Controls of the automatic ranks.

    python3 -B controls.py BUILD OUT LEAN DUMP WRITER

- The policy wins `holds` of each file of controls/, with the rank that its comment names. These files were written for this,
  so that they are won is no evidence of coverage.
- Each other model there is broken in one place. The same policy must find nothing. The kernel also checks a fair behavior on
  which the property is false, and that the source has no claim of `ProgressStatementV11` at all.
- `holds` with every name of the file changed, from another path, gets the same guesses and the same rank.
"""
import json
import re
import runpy
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
auto = runpy.run_path(str(HERE / "propose.py"))
fixed = runpy.run_path(str(HERE.parent / "check_controls.py"))
Auto, Request, graph_of, need = auto["Auto"], auto["Request"], auto["graph_of"], fixed["need"]
FAMILIES = ("gap", "empty")
BROKEN = {"unfair": "enabledness", "elsewhere": "descent", "raising": "descent"}  # what is to blame
PLACE = "formal/experimental/f0/frontend/v11_progress/auto/controls"


def attempt(paths: dict[str, Path], entry: str, model: str, name: str) -> tuple[Any, dict[str, object]]:
    run = Auto(Request(graph_of(entry, paths["dump"]), model), name, paths)
    return run, run.run_it()


def won(paths: dict[str, Path], file: str) -> str:
    run, record = attempt(paths, f"{PLACE}/{file}.spock", "holds", file)
    need(record["outcome"] == "won", f"{file}::holds: {record}")
    found = proposed(run)
    need(found["rank"] != 0, f"{file}::holds: the rank zero is enough")
    axioms = (run.dir / "SettledAudit.log").read_text().strip()
    return f"won\t{file}::holds after {record['guesses']} guesses\n{axioms}"


def proposed(run: Any) -> dict[str, Any]:
    (measure,) = json.loads((run.dir / "proposal.json").read_text())["measures"]
    return measure


def broken(paths: dict[str, Path], file: str, model: str) -> str:
    label = f"{file}::{model}"
    run, record = attempt(paths, f"{PLACE}/{file}.spock", model, file)
    need(record["outcome"] == "open" and record["blame"] == BROKEN[model], f"{label}: {record}")
    return f"no proof\t{label}, {record['guesses']} guesses, {record['blame']}; {fixed['disproved'](run, label)}"


def renamed(paths: dict[str, Path], file: str) -> str:
    """Only the names and the place of the file differ, so the search must take the same way."""
    text = (HERE / f"controls/{file}.spock").read_text()
    code = re.sub(r"//.*", "", text)
    kept = set(re.findall(r"\b[a-z_]+(?=\s*\()", "len( is_empty( eventually( weakly_fair(")) | {
        "struct", "impl", "action", "any", "require", "self", "fn", "model", "type", "init", "next", "invariants", "properties", "fairness", "true",
        "false", "Self", "Bool", "Temporal", "Set", "Int", "for", "in"}
    code = re.sub(r"\b[A-Za-z_]\w*\b", lambda m: m[0] if m[0] in kept else f"{'Q' if m[0][0].isupper() else 'q'}{m[0][::-1].lower()}", code)
    root = paths["out"] / f"renamed_{file}"
    (root / "elsewhere").mkdir(parents=True)
    (root / "elsewhere/other.spock").write_text(code)
    done = auto["subprocess"].run([paths["dump"], "elsewhere/other.spock"], cwd=root, capture_output=True, timeout=90)
    need(done.returncode == 0, f"{file}: the renamed source does not parse: {done.stderr.decode()[:300]}")
    runs = [Auto(Request(done.stdout, "q" + "holds"[::-1]), f"renamed_{file}_a", paths),
            Auto(Request(graph_of(f"{PLACE}/{file}.spock", paths["dump"]), "holds"), f"renamed_{file}_b", paths)]
    for run in runs:
        run.hint()
    need(runs[0].guesses == runs[1].guesses and proposed(runs[0])["helper"] == proposed(runs[1])["helper"],
         f"{file}: other names, other guesses: {runs[0].guesses} and {runs[1].guesses}")
    return f"same\t{file}::holds with other names, {runs[0].guesses} guesses"


def main() -> None:
    check = auto["check"]
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], sys.argv[1:], strict=True)}
    check["library"](paths, [*check["GOALS"], "V11TemporalSearch"])
    jobs = [lambda f=f: won(paths, f) for f in FAMILIES] + [lambda f=f: renamed(paths, f) for f in FAMILIES] + \
        [lambda f=f, b=b: broken(paths, f, b) for f in FAMILIES for b in BROKEN]
    with ThreadPoolExecutor(1) as pool:  # a budget counts the whole of this process
        print("\n".join(pool.map(lambda job: job(), jobs)))
    print(len(jobs), "controls of the automatic ranks passed")


if __name__ == "__main__":
    main()

"""Compare the v1.1 search with the Rust engine on small models at the edges of the language.

    python3 -B edges.py BUILD OUT LEAN DUMP SPOCK

OUT must not exist yet. Observed evidence, never a verdict. A v1.1 gap or refusal is listed, not
counted as agreement: it supports no claim, so it cannot be wrong.
"""
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
FILES = ["integers", "widths", "reading", "steps", "probes", "names", "order", "bounds", "bound_overflow", "rationals",
         "valid", "self_member", "bare_option", "bare_import",
         "types", "constant", "shared", "runtime", "constrained", "nat", "nat_constant", "ambiguous",
         "texts", "floats", "terminal", "omitted", "own_ok", "own_char", "linked",
         "stepped", "own_rational", "driven", "queued", "nested", "limits", "derived"]
# What the engine must report for controls/step_props.spock: the kind, the property and the trace. The
# search reads no step property, so V11StepControls.lean has the v1.1 side. The engine's trace of a
# fault stops at the source of the step.
STEPS = {
    "reaches": ("ok", None, []), "misses": ("step_property", "misses", [0, 1]),
    "disabled_target": ("error", None, [0]), "late_fault": ("ok", None, []),
    "float_nan": ("step_property", "misses_nan", [0, 1]),
    "float_zero": ("step_property", "reaches_negative_zero", [0, 1]),
    "float_targets": ("ok", None, []),
    "climbs": ("ok", None, []), "still": ("ok", None, []), "outside_holds": ("ok", None, []),
    "free": ("ok", None, []), "empty": ("ok", None, []),
    "outside": ("step_property", "never_four", [0, 1, 4]),
    "outside_step": ("step_property", "never_four", [0, 1, 4]),
    "shared": ("step_property", "not_from_two", [0, 2, 4]),
    "falling": ("step_property", "falls", [0, 1]),
    "ordered": ("step_property", "never_four", [0, 1, 4]),
    "false_first": ("step_property", "not_from_three", [0, 3, 4]),
    "faulting": ("error", None, [0, 3]), "fault_first": ("error", None, [0, 3]),
    "unanswered": ("error", None, [0, 3]),
    "bad_state": ("invariant", "below_four", [0, 1, 4]),
    "bad_outside": ("invariant", "below_four", [0, 1, 4]),
    "bad_source": ("invariant", "not_one", [0, 1]),
    "too_wide": ("ok", None, []), "wide_last": ("step_property", "never_four", [0, 1, 4]),
    # v1.1 does not read this property.
    "worded": ("ok", None, []), "worded_last": ("step_property", "never_four", [0, 1, 4]),
    # Past the engine's limit it has an error, and v1.1 has a gap.
    "too_many": ("error", None, [0]), "many_last": ("error", None, [0]),
}
RUN = """import V11Search
def main (args : List String) : IO Unit := do
  let g :: ms := args | return
  for m in ms do
    IO.println s!"model\\t{m}"
    let _ ← F0.V11.Search.main [g, m, "2000"]
"""


def ours(d: Path, name: str, models: list[str], build: Path, lean: Path, dump: Path) -> dict[str, list[str]]:
    # From the parent directory: the linker needs a nonempty root to resolve imports.
    data = subprocess.run([dump, f"controls/{name}.spock"], cwd=HERE, capture_output=True, check=True).stdout
    (d / "graph.json").write_bytes(data)
    (d / "Run.lean").write_text(RUN)
    found: dict[str, list[str]] = {}
    # A model on which Lean itself stops, such as a recursion without an end, has no result. The next ones go on.
    while left := models[len(found):]:
        r = subprocess.run([lean, "-j1", "--run", "Run.lean", "graph.json", *left], cwd=d, capture_output=True,
                           text=True, timeout=100, env=dict(os.environ, LEAN_PATH=str(build / "lib")))
        with (d / "search.log").open("a") as log:
            log.write(r.stdout + r.stderr)
        begun = 0
        for line in r.stdout.splitlines():
            key, *rest = line.split("\t")
            if key == "model":
                model, begun = rest[0], begun + 1
                found[model] = ["stopped"]
            else:
                found[model] = [key, *rest]
        if not begun:
            raise SystemExit(f"{name}: {r.stderr[:600]}")
    return found


def judge(name: str, model: str, mine: list[str], spock: Path) -> tuple[str, str]:
    r = subprocess.run([spock, "check", HERE / f"controls/{name}.spock", "--model", model, "--json", "--no-cache",
                        "--workers", "1"], capture_output=True, text=True, timeout=60)
    seen = json.loads(r.stdout)
    outcome, count, length = seen["outcome"], seen["distinct"], len(seen["trace"])
    note = f"{' '.join(mine)} | {outcome['kind']}, {count} states, trace {length}"
    if outcome["kind"] == "error" and not outcome.get("cause"):
        return "DISAGREES", f"{note}: {outcome['message']}"
    if mine[0] not in {"safe", "violation"}:
        return "no v1.1 verdict", note
    if mine[0] == "safe":
        same = outcome["kind"] == "ok" and count == int(mine[1])
    else:
        same = outcome["kind"] != "ok" and length == int(mine[1])
    return ("agrees" if same else "DISAGREES"), note


def stepped(model: str, spock: Path) -> tuple[str, str, str, str]:
    r = subprocess.run([spock, "check", HERE / "controls/step_props.spock", "--model", model, "--json",
                        "--no-cache", "--workers", "1"], capture_output=True, text=True, timeout=60)
    report = json.loads(r.stdout)
    name = report["outcome"].get("name")
    seen = (report["outcome"]["kind"], name and name.removeprefix("State::"),
            [s["state"]["x"] for s in report["trace"]])
    return "agrees" if seen == STEPS[model] else "DISAGREES", f"engine: {seen}", "step_props", model


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:6])
    out.mkdir()

    def compare(name: str) -> list[tuple[str, str, str, str]]:
        d = out / name
        d.mkdir()
        models = re.findall(r"^model (\w+)", (HERE / f"controls/{name}.spock").read_text(), re.M)
        found = ours(d, name, models, build, lean, dump)
        return [(*judge(name, m, found[m], spock), name, m) for m in models]

    with ThreadPoolExecutor(limited(6)) as pool:
        rows = [row for rows in pool.map(compare, FILES) for row in rows]
        listed = re.findall(r"^model (\w+)", (HERE / "controls/step_props.spock").read_text(), re.M)
        if sorted(listed) != sorted(STEPS):
            raise SystemExit("STEPS does not list the models of step_props.spock")
        rows += pool.map(lambda m: stepped(m, spock), STEPS)
    lines = [f"{result}\t{name}\t{model}\t{note}" for result, note, name, model in rows]
    (out / "edges.tsv").write_text("\n".join(lines) + "\n")
    for line in lines:
        if not line.startswith("agrees"):
            print(line)
    counts = Counter(result for result, *_ in rows)
    print(dict(counts))
    raise SystemExit("DISAGREES" in counts)


if __name__ == "__main__":
    main()

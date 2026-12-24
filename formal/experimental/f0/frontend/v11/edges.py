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
FILES = ["integers", "widths", "reading", "steps", "probes", "names", "order", "bounds", "rationals", "valid",
         "types", "constant", "shared", "runtime", "constrained", "nat", "nat_constant", "ambiguous",
         "texts", "terminal", "omitted", "own_ok", "own_char", "linked",
         "stepped", "own_rational", "driven", "queued", "nested"]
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
    r = subprocess.run([lean, "-j1", "--run", "Run.lean", "graph.json", *models], cwd=d, capture_output=True,
                       text=True, timeout=100, env=dict(os.environ, LEAN_PATH=str(build / "lib")))
    (d / "search.log").write_text(r.stdout + r.stderr)
    found, model = {}, ""
    for line in r.stdout.splitlines():
        key, *rest = line.split("\t")
        if key == "model":
            model = rest[0]
        else:
            found[model] = [key, *rest]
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


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:6])
    out.mkdir()

    def compare(name: str) -> list[tuple[str, str, str, str]]:
        d = out / name
        d.mkdir()
        models = re.findall(r"^model (\w+)", (HERE / f"controls/{name}.spock").read_text(), re.M)
        found = ours(d, name, models, build, lean, dump)
        return [(*judge(name, m, found[m], spock), name, m) for m in models]

    with ThreadPoolExecutor(6) as pool:
        rows = [row for rows in pool.map(compare, FILES) for row in rows]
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

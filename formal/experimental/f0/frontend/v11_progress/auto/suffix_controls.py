"""Compare with the engine and reject misplaced symbolic evidence for a restricted recurrence."""
import json
import runpy
import subprocess
import sys
from pathlib import Path

import suffix
from filtered import Open, auto

HERE = Path(__file__).resolve().parent
fixed = runpy.run_path(str(HERE.parent / "check_controls.py"))
need = fixed["need"]
PANEL = "formal/experimental/f0/frontend/v11_progress/auto/controls/paint.spock"


def compare(engine: Path, name: str, expected: str) -> None:
    result = subprocess.run([engine, "check", PANEL, "--model", name, "--no-cache", "--json"],
                            cwd=suffix.prove["ROOT"], text=True, stdout=subprocess.PIPE, timeout=60)
    row = json.loads(result.stdout)
    need(row["model"] == name, result.stdout)
    outcome = row["outcome"]
    if expected == "fairness":
        need(outcome["kind"] == "error" and outcome["cause"] == expected and bool(row["unchecked"]), result.stdout)
    else:
        need(not row["unchecked"] and outcome["kind"] == expected, result.stdout)
    if expected == "property":
        need(bool(row["trace"]), f"{name} needs an engine counterexample")
    print(f"Spock {name} {expected}, {row['distinct']} states", flush=True)


def controls(paths: dict[str, Path], engine: Path) -> None:
    def case(name: str) -> suffix.Constrained:
        request = auto["Request"](auto["graph_of"](PANEL, paths["dump"]), name)
        return suffix.Constrained(request, "paint", paths)

    for name in ("weak", "strong"):
        compare(engine, name, "ok")
        row = case(name)
        row.verify()
        need(row.restricted, "the restricted recurrence must be proved")
        print(f"checked {name}\n{(row.dir / 'SettledAudit.log').read_text().strip()}", flush=True)

    # Replace just the second restriction with the first, a service with
    # a non-step, or a state filter with one which blocks the fair action.
    for i, (piece, old, new) in enumerate([
        ("Disjointp0", "action0 action1", "action0 action0"),
        ("Member0p0", "raw context", 'raw (contextStub% "graph.json" "outside")'),
        ("Allowed0p0", "permitTask context", 'permitTask (contextStub% "graph.json" "blocked")'),
        ("Readyp0", " fair wanted", ' (suffixData% "graph.json" "stutter").1 wanted'),
    ]):
        text = (row.dir / f"{piece}.lean").read_text()
        need(old in text, piece)
        print(fixed["rejected"](row, i, piece, text.replace(old, new)), flush=True)

    compare(engine, "replace", "ok")
    tray = case("replace")
    tray.verify()
    need("detour" in tray.found, "the initial full tray needs a detour")
    print(f"checked replace\n{(tray.dir / 'SettledAudit.log').read_text().strip()}", flush=True)
    text = (tray.dir / "Allowed0p0.lean").read_text()
    need("fair detour helper0" in text, text)
    changed = text.replace("fair detour helper0", "fair ⟨[.lit (.int 0)], [], []⟩ helper0")
    print(fixed["rejected"](tray, 4, "constant detour rank", changed), flush=True)

    compare(engine, "stock_lost", "property")
    lost = case("stock_lost")
    try:
        lost.verify()
    except Open as e:
        need(e.blame == "safety" and "is lost" in str(e), f"stock_lost: {e}")
        print("open stock_lost  the guessed guard is not inductive", flush=True)
    else:
        raise SystemExit("a guard lost on an admitted step must not discharge recurrence")

    # Keep false implications and systems with no fair continuations open.
    # The last example is true, but a weak scheduling rule cannot certify it.
    for name, expected, reason in [
        ("overlap", "property", "two restrictions may allow the same change"),
        ("stutter", "property", "a fair stutter may miss the goal"),
        ("blocked", "fairness", "no admitted service or decreasing detour"),
        ("outside", "fairness", "no step of next"),
        ("no_room", "fairness", "no admitted service or decreasing detour"),
        ("strong_replace", "ok", "the fair action may leave the constraint"),
    ]:
        compare(engine, name, expected)
        test = case(name)
        try:
            test.verify()
        except Open as e:
            need(e.blame == "progress" and reason in str(e), f"{name}: {e}")
            print(f"open {name}  {reason}", flush=True)
        else:
            raise SystemExit(f"{name} should have no proof")


if __name__ == "__main__":
    controls(suffix.setup(sys.argv[1:6]), Path(sys.argv[6]).resolve())

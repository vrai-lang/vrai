"""Exercise the experimental constrained checker, including replay of misplaced proof pieces."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
filtered = runpy.run_path(str(HERE / "filtered.py"))
fixed = runpy.run_path(str(HERE.parent / "check_controls.py"))
SIGNAL = "formal/experimental/f0/frontend/v11_progress/auto/controls/signal.spock"
BROKEN = {
    "blocked": "the fair action may leave the constraint",
    "outside": "no step of next",
    "broken": "lose the trigger",
    "deferred": "fail to reply",
    "stutter": "no reply or changing action",
}


def controls(paths: dict[str, Path]) -> None:
    for name in ("strong", "many", "weak"):
        row = filtered["run"](paths, SIGNAL, name)
        row.verify()
        print(f"checked {name}\n{(row.dir / 'SettledAudit.log').read_text().strip()}", flush=True)

    # Keep the actual tracks from weak. Change one input of a task, or
    # exchange two tracks of the same type. Require a kernel mismatch.
    for i, (piece, old, new) in enumerate([
        ("Allowedp0", "permitTask context", 'permitTask (contextStub% "graph.json" "blocked")'),
        ("Memberp0", "raw context", 'raw (contextStub% "graph.json" "outside")'),
        ("Ready1p0", ") ready1 ", ") ready0 "),
        ("Change1p0", ") change1 ", ") change0 "),
    ]):
        text = (row.dir / f"{piece}.lean").read_text()
        fixed["need"](old in text, piece)
        print(fixed["rejected"](row, i, piece, text.replace(old, new)), flush=True)

    for name, reason in BROKEN.items():
        test = filtered["run"](paths, SIGNAL, name)
        try:
            test.verify()
        except filtered["Open"] as e:
            fixed["need"](e.blame == "progress" and reason in e.detail, f"{name}: {e}")
            print(f"open {name}  {e.detail}", flush=True)
        else:
            raise SystemExit(f"{name} should have no proof")


if __name__ == "__main__":
    controls(filtered["setup"](sys.argv[1:]))

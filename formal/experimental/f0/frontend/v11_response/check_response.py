"""Only tests. The proposer never reads an expected outcome."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_recurrence"))
from controls import compare
from run import RESPONSES

CASES = {
    "separate_starts": ("ok", "checked"),
    "strong": ("ok", "checked"),
    "weak": ("property", "open: fair pending cycle"),
    "forgotten": ("property", "open: fair pending cycle"),
    "last": ("property", "open: fair pending cycle"),
    "exit_only": ("fairness", "open: continuation"),
}

if __name__ == "__main__":
    compare(*sys.argv[1:], str(HERE / "controls.spock"), CASES, experiment=RESPONSES)

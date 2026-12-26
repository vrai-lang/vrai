import sys

from run_stability import HERE, STABILIZATION
from controls import compare

CASES = {
    "settles": ("ok", "checked"),
    "intermittent": ("property", "open: local condition"),
    "missing": ("property", "open: local condition"),
    "blocked": ("fairness", "open: continuation"),
    "filtered": ("ok", "checked"),
    "cycle": ("property", "open: changing cycle"),
}

if __name__ == "__main__":
    compare(*sys.argv[1:], str(HERE / "controls.spock"), CASES, experiment=STABILIZATION)

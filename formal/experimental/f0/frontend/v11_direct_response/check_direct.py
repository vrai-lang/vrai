import sys

from run_direct import HERE, DIRECT
from controls import compare

CASES = {
    "always_enabled": ("ok", "checked"),
    "alternating": ("property", "open: no fixed clause"),
    "nondeterministic": ("property", "open: no fixed clause"),
    "blocked": ("fairness", "open: continuation"),
}

if __name__ == "__main__":
    compare(*sys.argv[1:], str(HERE / "controls.spock"), CASES, experiment=DIRECT)

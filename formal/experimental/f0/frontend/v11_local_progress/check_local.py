import sys

from run_local import HERE, LOCAL
from controls import compare

CASES = {
    "progress": ("ok", "checked"),
    "partial_request": ("ok", "open: property"),
    "boundary": ("invariant", "open: local condition"),
    "stalled": ("property", "open: local condition"),
    "unstable": ("property", "open: local condition"),
    "early": ("property", "open: local condition"),
    "barred": ("fairness", "open: local condition"),
    "outside": ("fairness", "open: local condition"),
}

if __name__ == "__main__":
    compare(*sys.argv[1:], str(HERE / "controls.spock"), CASES, experiment=LOCAL)

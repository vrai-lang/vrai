"""Build this lane's library: that of `v11_sym` as far as it is needed, and the modules here."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
# Only the controls import the last three.
GOALS = ["StartFree", "StartFreeAudit", "CanonicalQuote", "V11Refuse", "V11Search", "V11Hint"]

if __name__ == "__main__":
    sys.path.append(str(HERE.parent))
    from suite_files import targets

    goals = targets(HERE.name, GOALS)
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_sym", HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")
    v11["build"](Path(sys.argv[1]), Path(sys.argv[2]), goals)

"""Build this lane's library: the v1.1 builder with the modules here."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
GOALS = ["V11Hint", "V11Slice", "V11Load", "V11Span", "V11StepFast", "V11RefineFast", "V11TemporalFast", "V11FastAudit", "CanonicalQuote", "SourceStatementV11",
         "StepStatementV11"]

if __name__ == "__main__":
    sys.path.append(str(HERE.parent))
    from suite_files import targets

    goals = targets(HERE.name, GOALS)
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    v11["ROOTS"].insert(0, HERE)
    v11["ROOTS"].append(F0 / "generic")
    v11["build"](Path(sys.argv[1]), Path(sys.argv[2]), goals)

"""Build this lane's library: the v1.1 builder with the modules here and those of `v11_cert`."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
GOALS = ["SymInduct", "SymEdge", "SymRefine", "StepStatementV11", "RefineStatementV11", "V11RefineQuote", "SymAudit",
         "SymRead", "SymHint", "V11Search", "V11RefineSearch", "CanonicalQuote", "SourceStatementV11"]

if __name__ == "__main__":
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")
    v11["build"](Path(sys.argv[1]), Path(sys.argv[2]), GOALS)

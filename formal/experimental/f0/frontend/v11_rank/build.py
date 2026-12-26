"""Build this lane's library: the v1.1 builder with the modules here, those of `v11_sym` and those of `v11_cert`."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
GOALS = ["RankSym", "RankHint", "RankAudit", "RankRefute", "RankingStatementV11", "SymRead", "CanonicalQuote"]


def roots(v11: dict) -> None:
    """Where the v1.1 builder looks for modules."""
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_sym", HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")


if __name__ == "__main__":
    sys.path.append(str(HERE.parent))
    from suite_files import targets

    goals = targets(HERE.name, GOALS)
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    roots(v11)
    v11["build"](Path(sys.argv[1]), Path(sys.argv[2]), goals)

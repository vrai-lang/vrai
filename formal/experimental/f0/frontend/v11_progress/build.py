"""Build the library of the progress checker through the shared cache: that of ../v11_sym, the ranking modules and the
modules here.

    python3 -B build.py BUILD LEAN

BUILD must not exist yet. RECEIPTS says whether the cache is used, as in `../v11_sym/receipts.py`. run.py and controls.py
take the smaller library of ../v11_sym/build.py as well as this one.
"""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
SYM = HERE.parent / "v11_sym"
MINE = ["Progress", "ProgressRead", "ProgressBind", "ProgressRule", "ProgressSym", "ProgressProve", "ProgressHint"]
STATEMENTS = ["ProgressStatementV11"]
GOALS = [*runpy.run_path(str(SYM / "build.py"))["GOALS"], *STATEMENTS, *MINE]


def roots(v11: dict) -> None:
    """Where the v1.1 builder looks for modules."""
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_rank", SYM, HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")


if __name__ == "__main__":
    sys.path[:0] = [str(F0), str(SYM)]
    import cache_build
    from receipts import asked_trust

    extra = [f"{m}={HERE / m}.lean" for m in MINE] + [f"{m}={HERE.parent / 'statement_v11' / m}.lean" for m in STATEMENTS]
    try:
        cache_build.build_layer(out=Path(sys.argv[1]).resolve(), layer="v11-sym", lean=Path(sys.argv[2]), goals=GOALS,
                                extra=extra, workers=6, trust=asked_trust())
    except cache_build.CacheError as e:
        raise SystemExit(f"error: {e}")

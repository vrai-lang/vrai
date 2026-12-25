"""Build what this directory imports, through the shared cache of `cache_build.py`.

    python3 -B build.py BUILD LEAN

BUILD must not exist yet. It has the library of `v11_sym` and the temporal semantics. RECEIPTS says whether the cache is
used, as in `v11_sym/receipts.py`. The modules of this directory are compiled by `run.py`, from source every time.
"""
import runpy
import sys
from pathlib import Path

SYM = Path(__file__).resolve().parents[1] / "v11_sym"

if __name__ == "__main__":
    goals = runpy.run_path(str(SYM / "build.py"))["GOALS"]
    sys.path[:0] = [str(SYM.parents[1]), str(SYM)]
    import cache_build
    from receipts import asked_trust

    try:
        cache_build.build_layer(out=Path(sys.argv[1]).resolve(), layer="v11-sym", lean=Path(sys.argv[2]),
                                goals=[*goals, "V11TemporalQuote"], workers=6, trust=asked_trust())
    except cache_build.CacheError as e:
        raise SystemExit(f"error: {e}")

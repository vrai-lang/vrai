"""Build this lane's library through the shared cache of `cache_build.py`.

    python3 -B build.py BUILD LEAN

BUILD must not exist yet. RECEIPTS says whether the cache is used, as in `receipts.py`.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
GOALS = ["SymInduct", "SymEdge", "SymRefine", "StepStatementV11", "RefineStatementV11", "V11RefineQuote", "SymAudit",
         "SymRead", "SymHint", "V11Search", "V11RefineSearch", "CanonicalQuote", "SourceStatementV11",
         "SymGeneral",
         "V11TemporalQuote",  # for ../v11_progress
         "V11FastC", "V11BehaviorQuote", "V11TemporalSearch", "TemporalStatementV11",  # for ../v11_confined
         "RankHint", "RankAudit", "RankingStatementV11"]  # for auto/, which also proposes rankings

if __name__ == "__main__":
    sys.path.append(str(HERE.parent))
    from suite_files import targets

    goals = targets(HERE.name, GOALS)
    sys.path.append(str(F0))
    import cache_build
    from receipts import asked_trust

    try:
        cache_build.build_layer(out=Path(sys.argv[1]).resolve(), layer="v11-sym", lean=Path(sys.argv[2]), goals=goals,
                                workers=6, trust=asked_trust())
    except cache_build.CacheError as e:
        raise SystemExit(f"error: {e}")

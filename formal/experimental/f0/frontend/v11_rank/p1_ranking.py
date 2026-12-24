"""The files that give a claim about a ranking its meaning, with their digests, as `v11/p1.py` lists them.

    python3 -B p1_ranking.py BUILD            the checked-in list is that of the sources and of this build
    python3 -B p1_ranking.py BUILD --write    write the list

The list is statement_v11/p1_ranking.json, the whole import closure of RankingStatementV11. The other lists do not
change with it.
"""
import runpy
import sys
from pathlib import Path

V11 = Path(__file__).resolve().parent.parent / "v11"

if __name__ == "__main__":
    flags = sys.argv[2:]
    if len(sys.argv) < 2 or flags not in ([], ["--write"]):
        raise SystemExit(__doc__)
    sys.path[:0] = [str(V11)]  # its `build` and `pins`, not the ones here
    p1 = runpy.run_path(str(V11 / "p1.py"))
    now = p1["found"](Path(sys.argv[1]).resolve(), "RankingStatementV11")
    p1["check"](p1["STATEMENTS"] / "p1_ranking.json", now, bool(flags))

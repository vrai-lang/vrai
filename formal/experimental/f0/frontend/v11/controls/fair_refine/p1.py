"""The files that give a claim of FairRefineStatementV11 its meaning, with their digests.

    python3 -B p1.py BUILD            the checked-in list is that of the sources and of this build
    python3 -B p1.py BUILD --write    write the list

As ../../p1.py does for the first two statements. The list is a file of its own, p1_fair_refine.json, so theirs do
not change with it.
"""
import sys
from pathlib import Path

LANE = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(LANE))
from p1 import STATEMENTS, check, found  # noqa: E402


def main() -> None:
    build, flags = Path(sys.argv[1]).resolve(), sys.argv[2:]
    if flags not in ([], ["--write"]):
        raise SystemExit(__doc__)
    check(STATEMENTS / "p1_fair_refine.json", found(build, "FairRefineStatementV11"), bool(flags))


if __name__ == "__main__":
    main()

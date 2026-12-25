"""The files that give an orbit claim its meaning, with their digests.

    python3 -B p1_orbit.py BUILD            the checked-in list is that of the sources and of this build
    python3 -B p1_orbit.py BUILD --write    write the list

This is the list of `p1.py` for one more statement. That file belongs to all lanes and names only the
older statements.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from p1 import STATEMENTS, check, found


def main() -> None:
    build, flags = Path(sys.argv[1]).resolve(), sys.argv[2:]
    if flags not in ([], ["--write"]):
        raise SystemExit(__doc__)
    check(STATEMENTS / "p1_orbit.json", found(build, "OrbitStatementV11"), bool(flags))


if __name__ == "__main__":
    main()

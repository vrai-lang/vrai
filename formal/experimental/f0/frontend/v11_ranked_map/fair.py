"""Experimental source-only choice of a fair refinement proof. Never issues a receipt."""
import argparse
from enum import Enum
from pathlib import Path
import subprocess
import sys
import tempfile

import ranked

sys.path.insert(0, str(ranked.HERE.parent / "v11_within_rank"))
import confined  # noqa: E402


class Route(Enum):
    FINITE = "finite"
    WITHIN = "within"
    RANKED = "ranked"


def select(lib: Path, dump: Path, entry: str, model: str) -> Route:
    with tempfile.TemporaryDirectory() as tmp:
        job = Path(tmp)
        graph = subprocess.check_output([dump, entry], cwd=ranked.ROOT)
        (job / "graph.json").write_bytes(graph)
        confined.run.propose(ranked.check.compiler(), lib, job, ranked.HERE / "FairRoute.lean", model)
        return Route((job / "route").read_text())


def prove(build: Path, job: Path, spock: Path, dump: Path, entry: str, model: str) -> Route:
    lib = build / "lib"
    route = select(lib, dump, entry, model)
    print(f"experimental, uncounted fair refinement via {route.value}", flush=True)
    if route is Route.RANKED:
        ranked.prove(build, job, dump, entry, model)
    elif route is Route.WITHIN:
        confined.checked(lib, job, spock, dump, entry, model)
    else:
        confined.run.prove(lib, job, spock, dump, entry, model)
    return route


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental-fair-refinement", required=True, action="store_true")
    for name in ("build", "job", "spock", "dump"):
        parser.add_argument(name, type=Path)
    parser.add_argument("source")
    parser.add_argument("model")
    args = parser.parse_args()
    try:
        prove(args.build.resolve(), args.job.resolve(), args.spock.resolve(), args.dump.resolve(),
              args.source, args.model)
    except (ranked.check.Refusal, subprocess.SubprocessError, OSError, ValueError) as error:
        sys.exit(f"no proof: {error}")


if __name__ == "__main__":
    main()

"""Experimental source-only dispatcher. Each success names the claim the kernel checked."""
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

import filtered
import suffix
from filtered import auto
from proposer import Proposer


@dataclass(frozen=True)
class Result:
    claim: Literal["Full", "Filter.Claim", "Suffix.Claim", "open"]
    detail: str


def check(paths: dict[str, Path], proposer: Proposer, slot: int, source: str) -> Result:
    """The slot keeps outputs apart even when two sources have the same file and model names."""
    entry, sep, model = source.rpartition("::")
    if not sep or not entry or not model:
        return Result("open", "reader: expected PATH.spock::MODEL")
    try:
        request = auto["Request"](auto["graph_of"](entry, paths["dump"]), model)
        ordinary = auto["Auto"](request, f"request{slot}", paths, proposer=proposer)
        description = ordinary.describe()
        if description["refines"]:
            return Result("open", "reader: no route for refinements")
        if description["constraints"]:
            response = suffix.Constrained(request, f"response{slot}", paths)
            response.asks = description
            response.verify()
            claim = "Suffix.Claim" if response.restricted else "Filter.Claim"
            return Result(claim, f"{response.row['constraints']}, safety omissions {response.row['exclusions']}")
        row = ordinary.run_it()
        if row["outcome"] == "won":
            return Result("Full", f"guesses={row['guesses']}, safety proposer={row['proposer']}")
        return Result("open", f"{row['blame']}: {row['detail']}")
    except (filtered.Open, auto["Exhausted"], subprocess.TimeoutExpired, ValueError, OSError) as error:
        # A writer may append a whole symbolic state after the reason.
        return Result("open", " ".join(str(error).split())[:400])


def setup(args: list[str]) -> tuple[dict[str, Path], Proposer]:
    paths = suffix.setup(args)
    return paths, Proposer.make(paths, paths["out"] / "safety")


def main() -> None:
    if len(sys.argv) < 7:
        raise SystemExit("expected BUILD OUT LEAN DUMP WRITER PATH.spock::MODEL ...")
    paths, proposer = setup(sys.argv[1:6])
    print(f"Experimental, uncounted. Policy {suffix.policy()}", flush=True)
    for slot, source in enumerate(sys.argv[6:]):
        result = check(paths, proposer, slot, source)
        print(source, result.claim, result.detail, sep="\t", flush=True)


if __name__ == "__main__":
    main()

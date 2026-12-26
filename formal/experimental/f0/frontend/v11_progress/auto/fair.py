"""Experimental source-only dispatcher. Each success names the claim the kernel checked."""
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

import filtered
from filtered import auto
from proposer import Proposer


@dataclass(frozen=True)
class Result:
    claim: Literal["Full", "Filter.Claim", "open"]
    detail: str


def prove(paths: dict[str, Path], proposer: Proposer, slot: int, request: auto["Request"],
          constrained: bool | None = None) -> auto["Auto"]:
    """Read one graph and select once. A caller's constraint reading can veto this choice, never override it."""
    ordinary = auto["Auto"](request, f"request{slot}", paths, proposer=proposer)
    description = ordinary.describe()
    if description["refines"]:
        raise filtered.Open("reader", "no route for refinements")
    held = bool(description["constraints"])
    if constrained is not None and held != constrained:
        raise filtered.Open("reader", "constraint drift")
    if held:
        response = filtered.Filtered(request, f"response{slot}", paths)
        response.asks = description
        response.verify()
        return response
    row = ordinary.run_it()
    if row["outcome"] != "won":
        raise filtered.Open(row["blame"], row["detail"])
    return ordinary


def check(paths: dict[str, Path], proposer: Proposer, slot: int, source: str) -> Result:
    """The slot keeps outputs apart even when two sources have the same file and model names."""
    entry, sep, model = source.rpartition("::")
    if not sep or not entry or not model:
        return Result("open", "reader: expected PATH.spock::MODEL")
    try:
        request = auto["Request"](auto["graph_of"](entry, paths["dump"]), model)
        proof = prove(paths, proposer, slot, request)
        if isinstance(proof, filtered.Filtered):
            return Result("Filter.Claim", f"{proof.row['constraints']}, safety omissions {proof.row['exclusions']}")
        return Result("Full", f"guesses={proof.guesses}, safety proposer={proof.record.get('proposer', '-')}")
    except (filtered.Open, auto["Exhausted"], subprocess.TimeoutExpired, ValueError, OSError) as error:
        # A writer may append a whole symbolic state after the reason.
        return Result("open", " ".join(str(error).split())[:400])


def setup(args: list[str]) -> tuple[dict[str, Path], Proposer]:
    paths = filtered.setup(args)
    return paths, Proposer.make(paths, paths["out"] / "safety")


def main() -> None:
    if len(sys.argv) < 7:
        raise SystemExit("expected BUILD OUT LEAN DUMP WRITER PATH.spock::MODEL ...")
    paths, proposer = setup(sys.argv[1:6])
    print(f"Experimental, uncounted. Policy {filtered.policy('auto/fair.py')}", flush=True)
    for slot, source in enumerate(sys.argv[6:]):
        result = check(paths, proposer, slot, source)
        print(source, result.claim, result.detail, sep="\t", flush=True)


if __name__ == "__main__":
    main()

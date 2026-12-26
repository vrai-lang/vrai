"""The one policy of the automatic proposer.

Every request gets these numbers. None of them is an option of `propose.py`, and no file or table changes one for a model.
What differs between two requests is derived from their sources, by the functions here, and only from the shape of the state,
never from a name, a path or a digest. `DIGEST` binds everything that decides what is proposed. A result counts for one digest.
"""
import hashlib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SYM = HERE.parent
# What decides a proposal: this lane, the parts of the synthesis loop that it runs, and the writers. Then what decides whether it
# is proved: how the programs are made, and what runs the kernel and the audits. The other Lean modules are not here. They are the
# library, which other lanes change too, and a receipt has the digest of its sources beside this one (`propose.library`).
DECIDES = ("auto/policy.py", "auto/propose.py", "auto/syntax.py", "auto/laws.py", "auto/pairs.py", "auto/guards.py", "auto/bounds.py",
           "auto/clausal.py", "auto/repeats.py", "auto/Request.lean", "synthesis/synth.py", "synthesis/language.py",
           "synthesis/limits.py", "synthesis/Probe.lean",
           "SymHint.lean", "../v11_rank/RankHint.lean",
           "auto/native.py", "synthesis/native.py", "native.py", "../v11_rank/native.py", "prove.py", "slots.py", "../v11_rank/rank.py")


@dataclass(frozen=True)
class Policy:
    # Splitting. A part of the state that is no number has its values listed. A number with at most `few` values, or as many as
    # another part has to list, may have them listed too, but only where no proof is found without that.
    few: int = 8
    most: int = 128
    room: int = 8  # the longest sequence of a kept state
    marks: int = 128  # indicator cells for counts
    guards: int = 256  # cases of a guard
    own: int = 4096  # cases of a clause at the source state
    limit: int = 4000  # cases of a refutation
    piece: int = 1000  # weight of one theorem
    each: int = 1  # theorems in a process, before the weights of `prove.py` join more
    # Seeds. One sample for every request, breadth first and then random walks. It suggests and discards candidates, and no
    # proof mentions it.
    states: int = 2000
    broad: int = 300
    walks: int = 64
    steps: int = 50_000  # steps through `init` that list the starts, and as many that draw some if there are more
    seed: int = 1
    # Candidates.
    terms: int = 16  # numbers of a state that a linear law may be about
    laws: int = 48
    parts: int = 32  # of one predicate of the source
    bounds: int = 160
    chain: int = 4  # numbers that are tried for one bound, one after the other
    far: int = 1 << 32  # the last bound that is tried: far from every number of a source, and from the end of an Int
    pairs: int = 6000  # pairs of literals that are looked at
    exclusions: int = 64
    clauses: int = 128
    rounds: int = 48  # failures that are answered, over all stages
    # Limits. CPU seconds of this process and all below it, and MB for each process.
    sample: float = 30.0  # only for a sample that costs far more than its counts say. The receipt shows it
    writer: float = 60.0
    leash: float = 10.0  # for the writer before a cheap search looks for a failure
    discovery: float = 120.0
    proof: float = 600.0
    memory: float = 8000.0


POLICY = Policy()


def digest() -> str:
    h = hashlib.sha256()
    for name in DECIDES:
        h.update(f"{name}\0".encode() + (SYM / name).read_bytes() + b"\0")
    return h.hexdigest()


DIGEST = digest()


@dataclass(frozen=True)
class Parts:
    """What `request parts` says of the numbers in a state: for each that has a range how many values it has, and whether its range is
    also that of a part whose values are fixed one by one, such as the keys of a map. And whether a step draws
    an integer from a range that is not one of those."""

    numbers: tuple[tuple[int, bool], ...]
    drawn: bool


def layout(shape: dict[str, Any], sample: dict[str, int], p: Policy = POLICY) -> dict[str, int]:
    """The options of the writer that a state of this shape gets, whatever is done with its numbers.

    `shape` is what `request read` says of the type, and `sample` has the longest sequence and the greatest integer in one. The
    starts are never listed. An integer that an operator without a rule reads is never taken value by value (`Move.pin`): such a
    request stays open."""
    common = dict(cap=max(p.few, shape["listed"]), span=1, marks=p.marks, guards=p.guards, own=p.own, limit=p.limit, piece=p.piece, sets=1,
                  pointwise=1)
    if shape["sequences"]:
        common["seq"] = min(p.room, max(1, sample["length"]))
    if shape["integers"]:
        common["ints"] = max(1, sample["greatest"])
    return common


def splits(common: dict[str, int], parts: Parts) -> list[dict[str, int]]:
    """The ways to treat numbers, in the order in which they are tried.

    1. No number is split into its values. Each is a term with two bounds, and an integer that a step draws is one too. What a proof
       asks of them is what the source compares. A key range is tried without cases first,
       then by name if the step needs a concrete key.
    2. The values are listed of those numbers whose range is that of a key, or of another part that is listed. Such a part is
       found or stored by its value, and a comparison says nothing about that.
    3. The values of all numbers are listed, if there are few, and drawn integers are taken one by one.

    A way that comes to the same as the one before it is left out."""
    small = [i for i, (size, _) in enumerate(parts.numbers) if 1 < size <= common["cap"]]
    whole = {**common, "single": 0, "drawn": 1}
    ways = [whole, {**whole, "single": sum(1 << i for i in small if parts.numbers[i][1])},
            {**whole, "single": sum(1 << i for i in small), "drawn": int(not parts.drawn)}]
    return [way for i, way in enumerate(ways) if way not in ways[:i]]


def fewer(way: dict[str, int], parts: Parts) -> list[tuple[str, dict[str, int]]]:
    """What a way lists, one after the other, and the way without that."""
    kept = [(str(i), {**way, "single": way["single"] & ~(1 << i)}) for i in range(len(parts.numbers)) if way["single"] >> i & 1]
    return kept + ([] if way["drawn"] or not parts.drawn else [("drawn", {**way, "drawn": 1})])


def words(options: dict[str, int]) -> list[str]:
    return [f"{k}={v}" for k, v in sorted(options.items())]

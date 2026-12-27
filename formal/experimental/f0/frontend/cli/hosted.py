"""The jobs of a hosted run of exercise.py and of ../v11_rank (.github/workflows/f0-cli.yml).

    python3 -B hosted.py "cli [ITEM ...]"

An item is a group of exercise.py, or `rank_controls` or `rank_prove`, the recipes of ../v11_rank. Without one, the run has all of
DEFAULT: the groups that replay a proof by induction, and both recipes. A change to the checker or the writer of ../v11_sym needs
them, and no other hosted run has them.
"""
import json
import sys

import exercise

RANK = ("rank_controls", "rank_prove")
DEFAULT = ("symbolic", "induction", "symbolic_continuation", "collisions", "symbolic_boundary", "symbolic_steps", "symbolic_maps", "rankings", "writers", *RANK)


def groups() -> set[str]:
    """The names that exercise.py takes. Its other methods are no groups."""
    names = {group.__name__ for batch in exercise.Exercise.groups() for group in batch}
    if collisions := names.intersection(RANK):
        raise ValueError(f"duplicate hosted names: {sorted(collisions)}")
    return names


def plan(run: str) -> dict[str, list[str]]:
    word, *items = run.split() or [""]
    if word != "cli":
        raise SystemExit("a run of these starts with `cli`")
    known = groups()
    if unknown := [x for x in items if x not in known and x not in RANK]:
        raise SystemExit(f"unknown: {', '.join(unknown)}. Use {', '.join(sorted(known))}, {' or '.join(RANK)}")
    items = list(dict.fromkeys(items or DEFAULT))
    return dict(groups=[x for x in items if x not in RANK], ranks=[x.removeprefix("rank_") for x in items if x in RANK])


if __name__ == "__main__":
    for key, names in plan(sys.argv[1]).items():
        print(f"{key}={json.dumps(names)}")

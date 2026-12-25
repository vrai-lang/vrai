"""Where the CPU time of a symbolic proof goes, and what its certificate of the steps is made of.

    python3 -B profile.py DIR [DIR ...]

A DIR holds stages.tsv, cert.json or both, as the directory of a model under the output of prove.py does. In the
artifacts of a hosted run, stages.tsv is in f0-result-*/ and cert.json in f0-prepared-*/.

Nothing here is part of a proof.
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

# The places of the constructors, in the order of the inductive types that `sym%` reads.
MOVE, ARMS, ANY, FRESH, MAPS, GUARD, DONE, COVER = 0, 1, 2, 3, 4, 5, 7, 9  # `Cert`
LEAF = 0  # `Case`
KEEP, DROP, CROSS, BAR, REST = 0, 1, 2, 3, 4  # `Land`


def nodes(term: Any) -> int:
    """The size of a part of a certificate, as prove.py counts it."""
    count, todo = 0, [term]
    while todo:
        x = todo.pop()
        count += 1
        if isinstance(x, list):
            todo += x
    return count


def landings(step: list[Any]) -> list[list[Any]]:
    """Every `Land` of a `StepCert`: of the top, of the groups and of their parts."""
    _, _, top, subs, _, _ = step
    found: list[list[Any]] = []
    certs = [top, *(c for group, parts in subs for c in (group, *parts))]
    cases = []
    while certs:
        t = certs.pop()
        if t[0] == MOVE:
            certs += t[2]
        elif t[0] in (ARMS, ANY, COVER):
            certs += t[1]
        elif t[0] in (FRESH, MAPS):
            certs.append(t[1])
        elif t[0] == GUARD:
            certs.append(t[2])
        elif t[0] == DONE:
            cases.append(t[1])
    while cases:
        t = cases.pop()
        if t[0] == LEAF:
            found.append(t[1])
        else:
            cases += t[2]
    return found


def certificate(path: Path) -> None:
    """What the certificate of the steps is made of, in nodes."""
    step = json.loads(path.read_text())["step"]
    _, _, top, subs, _, _ = step
    whole = nodes(top) + sum(nodes(g) + sum(nodes(p) for p in parts) for g, parts in subs)
    made, count = defaultdict(int), defaultdict(int)
    for land in landings(step):
        if land[0] == DROP:
            count["excluded"] += 1
            for i, why in enumerate(land[4]):
                made[f"excluded state, invariant {i} of the model"] += nodes(why)
        elif land[0] in (KEEP, REST):
            count["kept"] += 1
            made["kept state, predicates of the hint"] += nodes(land[-1])
            made["kept state, cells"] += nodes(land[2])
    print(f"certificate of the steps: {whole} nodes, {path.stat().st_size // 1000} kB, "
          f"{count['kept']} kept and {count['excluded']} excluded leaves")
    for what, size in sorted(made.items(), key=lambda x: -x[1]):
        print(f"  {size:>8} {100 * size / whole:5.1f}%  {what}")


def stages(path: Path) -> None:
    """CPU seconds and peak memory of the processes, by the kind of their module."""
    kinds: dict[str, list[tuple[float, float]]] = defaultdict(list)
    for line in path.read_text().splitlines():
        name, seconds, peak = line.split("\t")
        kinds[re.sub(r"\d+(Alone\d+)?$", "", name)].append((float(seconds), float(peak)))
    total = sum(s for ran in kinds.values() for s, _ in ran)
    print(f"{total:.1f} CPU s in {sum(map(len, kinds.values()))} processes")
    for kind, ran in sorted(kinds.items(), key=lambda x: -sum(s for s, _ in x[1])):
        seconds = sum(s for s, _ in ran)
        print(f"  {seconds:>8.1f} {100 * seconds / total:5.1f}%  {kind}: {len(ran)} processes, "
              f"at most {max(s for s, _ in ran):.1f} s and {max(p for _, p in ran):.0f} MB")


def report(directory: Path) -> None:
    for name, show in (("stages.tsv", stages), ("cert.json", certificate)):
        if (directory / name).exists():
            show(directory / name)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        print(arg)
        report(Path(arg))

"""Leave out the predicates of a hint that no obligation needs. Untrusted: it only chooses the writer's option `skip`.

    python3 -B prune.py BUILD OUT LEAN DUMP WRITER FILE::MODEL [HINT.spock::MODEL]

This is an assisted benchmark. The hint is a known invariant, so nothing here is automatic coverage.

A predicate is needed if an obligation other than the predicates uses it: an invariant of the model, the range check, the way on
from a state, or a branch that is closed because the predicate is false there. A predicate that the preservation of a needed one
uses is needed too, up to a fixed point. This is read from the certificate, where each reason names its hypotheses. The
writer takes the first reason that it finds, so what the certificate uses may be more than what is needed. Two things follow:

- the writer is asked again without the others, until nothing more falls away (`trace`);
- then each group of predicates that one function of the hint gives is left out for a try, and stays out if the writer still
  makes a certificate (`delete`), the largest group first.

The writer always proves every obligation of the model from what is left, or fails. The kernel checks the proof of the result in
`bench.py`, with the starts, the preservation and every invariant of the model.
"""
import json
import re
import runpy
import subprocess
import sys
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE.parent / "prove.py"))

# The places of the constructors, in the order of the inductive types that `sym%` reads.
MOVE, ARMS, ANY, FRESH, MAPS, GUARD, OFF, DONE, HOLE, COVER = range(10)  # `Cert`
LEAF, SPLIT = 0, 1  # `Case`: a leaf, or a move with a case for each context
VACUOUS, PART = 2, 4  # `Move`
T_LEAF, T_MOVE, T_FLIP, T_COND, T_KNOW, T_EACH, T_LET, T_CALL, T_MATCH = range(9)  # `Total`
W_CASE, W_PARTS, W_HYP, W_SAME = range(4)  # `Why`
KEEP, REST = 0, 4  # `Land`
RANGE, LIVE, INV = 0, 1, 2  # `Own`
TERMINAL = 1  # `Live`

Hyps = tuple[frozenset[int], ...]  # which predicates of the hint each hypothesis in scope comes from
NONE: frozenset[int] = frozenset()


@dataclass
class Uses:
    """The predicates that the obligations use, and that the preservation of each predicate uses."""
    goals: set[int]
    keeps: dict[int, set[int]]

    def needed(self) -> set[int]:
        found, todo = set(self.goals), list(self.goals)
        while todo:
            for q in self.keeps.get(todo.pop(), ()):
                if q not in found:
                    found.add(q)
                    todo.append(q)
        return found


def moved(m: list[Any], hyps: Hyps, used: set[int]) -> Hyps:
    """The hypotheses after a move. A hypothesis that is false closes the branch, so the branch uses it."""
    if m[0] == VACUOUS:
        used |= hyps[m[1]]
    if m[0] == PART:
        return (hyps[m[1]], *hyps)
    return hyps


def total(t: list[Any], hyps: Hyps, used: set[int]) -> None:
    kind = t[0]
    if kind == T_MOVE:
        inner = moved(t[1], hyps, used)
        for kid in t[2]:
            total(kid, inner, used)
    elif kind in (T_FLIP, T_LET, T_CALL, T_MATCH):
        total(t[1], hyps, used)
    elif kind == T_COND:
        total(t[1], hyps, used)
        total(t[2], (NONE, *hyps), used)
        total(t[3], (NONE, *hyps), used)
    elif kind == T_KNOW:
        total(t[2], hyps, used)
        total(t[3], (NONE, *hyps), used)
    elif kind == T_EACH:
        for kid in t[1]:
            total(kid, hyps, used)


def cases(t: list[Any], hyps: Hyps, used: set[int]) -> Iterable[tuple[Any, Hyps]]:
    """The leaves of a `Case`, each with its hypotheses."""
    if t[0] == LEAF:
        yield t[1], hyps
        return
    inner = moved(t[1], hyps, used)
    for kid in t[2]:
        yield from cases(kid, inner, used)


def why(w: list[Any], hyps: Hyps, used: set[int]) -> None:
    if w[0] == W_CASE:
        for _ in cases(w[1], hyps, used):
            pass
    elif w[0] == W_PARTS:
        total(w[1], hyps, used)
    else:
        used |= hyps[w[1]]


def ends(t: list[Any], subs: list[Any], hyps: Hyps, used: set[int]) -> Iterable[tuple[Any, Hyps]]:
    """The leaves of a `Cert` with its holes filled. A group's own holes are its parts."""
    kind = t[0]
    if kind == MOVE:
        inner = moved(t[1], hyps, used)
        for kid in t[2]:
            yield from ends(kid, subs, inner, used)
    elif kind in (ARMS, ANY, COVER):
        for kid in t[1]:
            yield from ends(kid, subs, hyps, used)
    elif kind in (FRESH, MAPS):
        yield from ends(t[1], subs, hyps, used)
    elif kind == GUARD:
        total(t[1], hyps, used)
        yield from ends(t[2], subs, (NONE, *hyps), used)
    elif kind == DONE:
        yield from cases(t[1], hyps, used)
    elif kind == HOLE:
        found = subs[t[1]]
        group, parts = found if isinstance(found[0], list) else (found, [])
        yield from ends(group, parts, hyps, used)


def uses(cert: dict[str, Any]) -> Uses:
    """Which predicates of the hint the certificate of the steps uses, and what for."""
    if "edges" in cert or cert["requests"]:
        raise ValueError("step properties and requests are goals that this does not read")
    preds = len(cert["hint"][4])
    _, _, run, subs, own, own_subs = cert["step"]
    limits = None
    found = Uses(set(), {i: set() for i in range(preds)})
    hyps: Hyps = tuple(frozenset([i]) for i in range(preds))
    for land, inner in ends(run, subs, hyps, found.goals):
        if land[0] not in (KEEP, REST):
            raise ValueError("a model with constraints: its hypotheses start with them, which this does not read")
        limits = len(land[1])
        if limits:
            raise ValueError("a model with constraints: its hypotheses start with them, which this does not read")
        for i, w in enumerate(land[-1]):
            why(w, inner, found.keeps[i])
    for owed, inner in ends(own, own_subs, hyps, found.goals):
        # The leaf of the source state is itself an `Own`.
        if owed[0] == INV:
            why(owed[1], inner, found.goals)
        else:
            for leaf, deeper in cases(owed[1], inner, found.goals):
                if owed[0] == LIVE and leaf[0] == TERMINAL:
                    why(leaf[1], deeper, found.goals)
    return found


def kinds(cert: dict[str, Any]) -> Counter[str]:
    """How the predicates are proved in the kept states."""
    names = ("cases", "parts", "hypothesis", "frame")
    _, _, run, subs, _, _ = cert["step"]
    hyps: Hyps = tuple(frozenset([i]) for i in range(len(cert["hint"][4])))
    return Counter(names[w[0]] for land, _ in ends(run, subs, hyps, set()) if land[0] in (KEEP, REST) for w in land[-1])


class Writer:
    """The certificate writer on one model and one hint, with some predicates left out."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path]) -> None:
        self.model = prove["Model"](row, paths)
        self.row, self.writer = row, paths["writer"]
        self.dir: Path = self.model.dir
        self.model.hint()
        self.asked = 0
        source = "hint.json" if row["hint"] != "-" else "graph.json"
        name = row["hint"].split("::")[1] if row["hint"] != "-" else row["model"]
        self.args = ["graph.json", row["model"], source, name]
        self.options = [] if row["options"] == "-" else row["options"].split()

    def ask(self, skip: int) -> dict[str, Any] | None:
        """A certificate without the predicates of SKIP, or nothing."""
        self.asked += 1
        out = self.dir / "try.json"
        out.unlink(missing_ok=True)
        ran = subprocess.run([self.writer, *self.args, out.name, *self.options, f"skip={skip}"], cwd=self.dir,
                             capture_output=True, text=True, timeout=900)
        return json.loads(out.read_text()) if ran.returncode == 0 else None

    def labels(self) -> list[str]:
        """What each predicate says, after the number of the function of the hint that it is from."""
        ran = subprocess.run([self.writer, *self.args, "labels.json", *self.options, "log=1"], cwd=self.dir,
                             capture_output=True, text=True, timeout=900)
        return [m[1] for m in re.finditer(r"^label \d+ (.*)$", ran.stderr, re.M)]


def without(preds: int, kept: set[int]) -> int:
    return sum(1 << i for i in range(preds) if i not in kept)


def prune(w: Writer) -> dict[str, Any]:
    """The predicates that stay after each way to leave some out."""
    started = time.monotonic()
    labels = w.labels()
    whole = w.ask(0)
    if whole is None:
        raise SystemExit("the whole hint makes no certificate")
    preds = len(whole["hint"][4])
    if len(labels) != preds:
        raise ValueError(f"{len(labels)} labels for {preds} predicates")
    group = [x.split(":", 1)[0] for x in labels]
    kept, rounds = set(range(preds)), []
    cert = whole
    while True:
        order = sorted(kept)
        needed = {order[i] for i in uses(cert).needed()}
        rounds.append(len(needed))
        if needed == kept:
            break
        found = w.ask(without(preds, needed))
        if found is None:
            rounds.append(-1)  # the certificate says that they suffice, but the writer looks in another way without the others
            break
        kept, cert = needed, found
    traced = set(kept)
    tried = []
    for g in sorted({group[i] for i in kept}, key=lambda g: (-sum(group[i] == g for i in kept), g)):
        rest = {i for i in kept if group[i] != g}
        found = w.ask(without(preds, rest)) if rest or not kept else None
        tried.append([g, sum(group[i] == g for i in kept), found is not None])
        if found is not None:
            kept, cert = rest, found
    return dict(predicates=preds, groups=[[g, sum(x == g for x in group)] for g in dict.fromkeys(group)], traced=len(traced),
                rounds=rounds, traced_skip=without(preds, traced), kept=len(kept), tried=tried, skip=without(preds, kept),
                asked=w.asked, seconds=round(time.monotonic() - started, 1), before=dict(kinds(whole)), after=dict(kinds(cert)),
                labels=[labels[i][:160] for i in sorted(kept)])


def row_for(name: str, hint: str | None) -> dict[str, str]:
    """The row of ../targets.tsv, ../open.tsv or probes.tsv, with another hint if one is given."""
    rows = [r for path in (HERE.parent / "targets.tsv", HERE.parent / "open.tsv", HERE / "probes.tsv") for r in prove["v11"]["table"](path)]
    row = next((r for r in rows if prove["named"](r) == name), None)
    if row is None:
        raise SystemExit(f"{name} is not in targets.tsv, open.tsv or probes.tsv")
    return dict(row, hint=hint) if hint else row


def main() -> None:
    paths = dict(zip(("build", "out", "lean", "dump", "writer"), (Path(x).resolve() for x in sys.argv[1:6]), strict=True))
    name, hint = sys.argv[6], sys.argv[7] if len(sys.argv) > 7 else None
    paths["out"].mkdir(parents=True)
    found = prune(Writer(row_for(name, hint), paths))
    (paths["out"] / "pruned.json").write_text(json.dumps(found, indent=1) + "\n")
    print(json.dumps(found, indent=1))


if __name__ == "__main__":
    main()

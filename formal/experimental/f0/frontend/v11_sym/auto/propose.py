"""Propose a symbolic proof for a request, from its source alone. Untrusted.

    python3 -B propose.py BUILD OUT LEAN DUMP NATIVE FILE::MODEL ...

BUILD is a library of `../build.py` and NATIVE has the programs of `native.py`. FILE is any source, and `surface_ast_dump`
reads it with its imports. From then on the graph and the name of the model are the only inputs. There is no option for a
model, no table of models and no hint: every number is in `policy.py`, and what differs between two requests is derived from
their graphs.

1. **Read.** What the claim can cover, and the shape of the state (`Request.lean`). A sample of reachable states.
2. **Split.** Numbers are terms, and proofs compare them as the source does. Only if that fails are the values of some listed, and of
   all at the end (`policy.splits`). What the proof does not need is taken back, and the receipt says what was needed.
3. **Strengthen.** The declared invariants alone. If they are not inductive, also the predicates that the source has and the linear
   laws of the sample and bounds from the numbers of the source, without those that a step loses. What is still missing comes
   from the counterexamples to induction, by the
   loop of `../synthesis`.
4. **Cover.** Step properties and refinements, both or one or none, and every ranking. The claim is the one that leaves out least.
5. **Prove.** `../prove.py` or `../../v11_rank/rank.py` has the kernel check it, and the audits decide.

An outcome is `safe` with a proof and its audit, `violation` with a run that the kernel replays, or `open` with the reason. `open`
says nothing about the model.
"""
import csv
import errno
import hashlib
import itertools
import json
import os
import random
import runpy
import subprocess
import sys
import threading
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SYM = HERE.parent
sys.path[:0] = [str(HERE), str(SYM / "synthesis")]
import synth  # noqa: E402
from language import DATA, MAP, RANGE, RAT, SEQ, SET, TUPLE, Cube, Literal, Sample, Type, Unsupported, Value, frozen  # noqa: E402
from bounds import Bound, bounds  # noqa: E402
from clausal import Clausal  # noqa: E402
from guards import projected  # noqa: E402
from laws import laws, phases, rational_grid, rational_laws, sequence_laws, windows  # noqa: E402
from pairs import exclusions, given  # noqa: E402
from limits import Budget, Exhausted, Watch, now  # noqa: E402
from repeats import repeats  # noqa: E402
from policy import DIGEST, POLICY, Parts, Policy, fewer, layout, splits, words  # noqa: E402
from syntax import Node, Written, extended, fresh, taken  # noqa: E402
from synth import AUDIT, QUESTION, Clause, Failure, Log, Open, Synth, Violation  # noqa: E402

prove = synth.prove
rank = runpy.run_path(str(SYM.parent / "v11_rank/rank.py"))
REPOSITORY = str(prove["ROOT"]) + os.sep
ORIGINS = {"source": "predicate of the source", "guard": "init rule", "once": "no repeats", "bound": "bounds rule",
           "law": "law of the sample", "pair": "pair of the sample", "guarded": "guarded pair of the sample", "cti": "search"}
EAGER = ("source", "guard", "once", "pair", "guarded", "bound", "law")  # which candidate is used first if several exclude the same state
ALWAYS = 1 << 20  # the frame of a conjecture, which is in every frame until it is dropped
MAPS = ("image", "seen", "opened", "moved")
FIELDS = ("model", "outcome", "kind", "scope", "claim", "covers", "split", "numbers", "cases", "pinned", "sample", "sample_all",
          "sample_cut", "rounds", "invariants", "origins",
          "discovery_cpu_s", "replay_cpu_s", "audit_cpu_s", "peak_mb", "graph", "policy", "library", "first_failed", "last_failed", "detail")
_proposing = threading.local()


def _withhold(event: str, args: tuple[Any, ...]) -> None:
    """A proposal comes from the request. While one is made, this process opens nothing of the repository."""
    allowed = getattr(_proposing, "out", None)
    if event == "open" and allowed is not None and isinstance(args[0], (str, os.PathLike)):
        path = os.path.abspath(os.fspath(args[0]))
        if path.startswith(REPOSITORY) and not path.startswith(allowed):
            raise PermissionError(f"withheld from a proposal: {path}")


sys.addaudithook(_withhold)


@dataclass(frozen=True)
class Request:
    """All that a proposal may depend on."""
    graph: bytes
    model: str

    @property
    def digest(self) -> str:
        return hashlib.sha256(self.graph).hexdigest()


@dataclass
class Proposal:
    """What `prove.py` gets in the place of a row. `strategy` has no name in it, so two sources that differ only in names,
    places or layout must agree on it."""
    model: str
    hint: str
    hint_graph: Node
    options: list[str]
    claim: str  # `safety` or `ranking`
    ranking: int | None
    exclusions: str
    constraints: str
    open: str
    covers: list[str]
    strategy: dict[str, Any]


def origins(proposal: Proposal, declared: int) -> str:
    """How many of the clauses of a proof come from where. Count declared predicates used for induction."""
    found = [f"declared {declared}"] if declared else []
    kinds = [x[0] for x in proposal.strategy["invariants"]]
    return ", ".join(found + [f"{name} {kinds.count(k)}" for k, name in ORIGINS.items() if k in kinds]) or "none"


def listed(settings: list[tuple[str, int]]) -> str:
    return ",".join(f"{k}@{i}" for k, i in settings) or "-"


class Slow(Exception):
    """The writer needs more time, and nothing is known to fail."""


class Auto(Synth):
    """The loop of `../synthesis` for a request, with conjectures from the source and the sample."""

    def __init__(self, request: Request, paths: dict[str, Path], policy: Policy = POLICY) -> None:
        self.request, self.policy, self.paths, self.seed = request, policy, paths, policy.seed
        self.rounds, self.most, self.limit = policy.rounds, policy.clauses, policy.states
        self.budget = Budget(policy.discovery, policy.memory)
        self.until = policy.discovery  # CPU seconds of the budget at which this way to split ends
        self.random = random.Random(policy.seed)
        self.name, self.digest = request.model, request.digest
        self.graph: Node = json.loads(request.graph)
        self.used = taken(self.graph)
        self.hint_name = fresh("proposal", set(self.used))
        self.row = dict(entry="request.spock", adds="-", model=request.model, exclusions="-", constraints="-", states="-",
                        hint="-", options="-", each=str(policy.each))
        self.model = prove["Model"](self.row, paths)
        self.dir: Path = self.model.dir
        (self.dir / "graph.json").write_bytes(request.graph)
        self.log = Log(self.dir / "log.jsonl")
        self.ways: list[dict[str, int]] = []  # how numbers can be treated, and the place of the way that is used
        self.way = 0
        self.options: list[str] = []
        self.needs: dict[str, list[str]] = {}  # what is listed of the numbers, and what fails without
        self.cases: dict[str, dict[str, int]] = {}  # by phase: what the last certificate asks about numbers
        self.asked, self.round = 0, 0
        self.shed = False  # the last failure dropped a conjecture
        self.closed = False  # the sample has every state that a run reaches
        self.cut = False  # the clock, and not a count, ended the sample
        self.lost: list[str] = []  # what the writer could not close, for the receipt only
        self.trail: list[Any] = []  # what was tried, without a name
        self.reset()
        self.log.say("begin", model=request.model, graph=self.digest, policy=DIGEST, at=now(), limits=asdict(policy))

    def reset(self) -> None:
        self.clauses: list[Clause] = []
        self.conjectures: dict[str, Any] = {}  # by text: where it is from
        self.looser: dict[str, tuple[Bound, ...]] = {}  # by text of a bound: what takes its place
        self.idle: set[str] = set()  # conjectures that no failure has asked for yet
        self.frame, self.stopped, self.met, self.looked = 1, False, [], 0
        self.patient = False  # nothing is known to fail, and there is nothing plain to add: only time is missing

    # What the request says

    def read(self) -> None:
        done = self.budget.run([self.paths["native"] / "request", "read", "graph.json", self.name, self.policy.most, "request.json"],
                               self.dir, QUESTION)
        if done.code:
            raise Open("unsupported", done.said.strip()[-300:] or f"stopped by {done.killed}")
        self.asks = json.loads((self.dir / "request.json").read_text())
        self.omitted = [(k, i) for k, i in self.asks["omitted"]]
        self.row.update(exclusions=self.excluded(self.omitted), constraints=listed(self.asks["constraints"]))

    def excluded(self, left: list[tuple[str, int]]) -> str:
        """These settings as a row of `prove.py` has them. A refinement has the spec and the map that it asks for."""
        plain = [f"{k}@{i}" for k, i in left if k != "refines"]
        return ",".join(plain + [f"refines@{i}:{spec}:{via}" for i, spec, via in self.asks["pending"] if ("refines", i) in left]) or "-"

    def probe(self, *args: object, most: float = QUESTION) -> Any:
        """A question to `Probe`. Its hint model has our name, and too many starts to list are answered from one."""
        if args[0] == "reach":
            return self.sampled(*args[1:])
        args = tuple(self.hint_name if x == "synth" else x for x in args)
        done = super().probe(*args, most=min(most, self.left))
        return done

    def sampled(self, graph: object, model: object, out: object, limit: object, broad: object, seed: object) -> Any:
        """The sample of this lane, from the source and nothing else. Its size is counted in states and steps, so that every machine
        has the same one. If the clock still stops it, a tenth is taken, and the receipt says so."""
        p = self.policy
        for part in (1, 10):
            done = self.budget.run([self.paths["native"] / "request", "sample", graph, model, out, int(str(limit)) // part, p.broad // part,
                                    p.walks // part, seed, p.steps // part, p.most], self.dir, p.sample)
            if not done.killed:
                break
            self.cut = True
            self.log.say("sample-stopped", by=done.killed)
        return done

    @property
    def left(self) -> float:
        """CPU seconds for this way to split. At least one, so that a limit is met by a process and never by a crash."""
        return max(1.0, min(self.until - self.budget.cpu, self.budget.left))

    def load(self) -> None:
        for args in (("types", "graph.json", self.name, "types.json"),
                     ("reach", "graph.json", self.name, "reach.json", self.limit, self.policy.broad, self.seed)):
            done = self.probe(*args)
            if done.killed:
                raise Open("timeout", f"the {args[0]} of the source were stopped by a limit of {done.killed}")
            if done.code:
                raise Open("unsupported", done.said.strip()[-300:])
        found = json.loads((self.dir / "reach.json").read_text())
        if not found["states"]:
            raise Open("unsupported", "no admitted start is known")
        samples = found["states"] if self.asks["hasMaps"] else found["states"][:1]
        self.language = Written(json.loads((self.dir / "types.json").read_text()), samples, self.graph)
        self.clausal = Clausal(self.graph, self.asks["owner"], self.policy.parts)
        self.named = self.language.invariants
        self.language.invariants = [x for path in self.named for x in self.clausal.of(path) or [path]]
        self.sample = Sample(self.language)
        for v, parent in zip(found["states"], found["parents"], strict=True):
            self.sample.add(v, parent)
        self.starts = sum(p is None for p in found["parents"])
        # Every successor of a start is known only if none was left out for a limit.
        self.closed = found["closed"]
        self.first = found["all"] and found["starts"] <= self.starts and (found["closed"] or self.expanded())
        self.log.say("sample", states=len(self.sample.states), closed=found["closed"], starts=found["starts"], gap=found["gap"],
                     observations=len(self.language.observations), skipped=self.language.skipped, mute=self.language.mute)
        if found["failed"]:
            raise Violation(self.sample.path(found["failed"][0]))
        self.initial_maps = {tuple(path): (shortest, entries) for path, shortest, entries in found["initialMaps"]}
        self.numbers = dict(length=found["length"], greatest=found["greatest"])

    # Hints

    def hint(self, clauses: list[str]) -> str:
        self.asked += 1
        name = f"q{self.asked}.json"
        try:
            graph = self.extended(clauses)
        except Unsupported as e:
            raise Open("language", str(e)) from e
        (self.dir / name).write_text(json.dumps(graph))
        return name

    def extended(self, clauses: list[str]) -> Node:
        asked = [*self.language.invariants, *(self.language.trees[c] for c in clauses)]
        return extended(self.graph, self.name, self.hint_name, self.language.owner, asked, self.used)

    def drop(self, graph: str) -> None:
        (self.dir / graph).unlink()

    def offers(self, state: Any, doubted: Any) -> list[Cube]:
        if self.language.mute:
            raise Open("language", self.language.mute)
        cubes = super().offers(state, doubted)
        kept = [c for c in cubes if self.language.symbolic(c)]
        self.log.say("symbolic", cubes=len(cubes), kept=len(kept))
        return kept

    def widen(self, kept: dict[int, Any], i: int, ordered: bool, shades: Any) -> None:
        """A quantity is bounded on one side, or it is not in the cube in a way that a clause may use."""
        x = kept[i]
        t = x.seen.type
        if t[0] != RANGE or not isinstance(x.allowed, frozenset) or t in self.language.indices:
            return super().widen(kept, i, ordered, shades)
        every, (v,) = self.language.values(t) or [], x.allowed
        for wide in (frozenset(u for u in every if u >= v), frozenset(u for u in every if u <= v)):
            kept[i] = Literal(x.seen, wide)
            if len(wide) < len(every) and shades.free(kept, ordered):
                return
        kept[i] = x

    def cost(self, cube: Cube) -> float:
        """Ties are broken by what a cube shows and never by its text, which has names."""
        tie = int.from_bytes(hashlib.sha256(repr(self.shape_of(cube)).encode()).digest()[:4], "big") / (1 << 32)
        return super().cost(cube) + 1e-6 * tie

    def shape_of(self, cube: Cube) -> list[Any]:
        """A cube without a name: places of observations, and values."""
        return [cube.ordered, *sorted([self.language.place[x.seen], sorted(map(repr, x.allowed)) if isinstance(x.allowed, frozenset)
                                       else list(x.allowed)] for x in cube.literals)]

    # Conjectures

    def predicates(self, inductive: bool) -> list[tuple[str, Any, Any]]:
        """The inductive predicates and state constraints, or predicates that might strengthen the assertions."""
        offered: list[tuple[str, Any, Any]] = []
        owner = self.asks["owner"]
        paths = [f"{owner}::{x}" for x in self.asks["predicates"]] if "#" not in owner else []
        if inductive and not all(x in paths for x in self.asks["inductive"]):
            return []
        # What the author calls inductive comes first, then the others in the order of the source.
        names = self.asks["inductive"] + (self.asks["limits"] if inductive else [])
        named = [x for x in names if x in paths]
        for x in dict.fromkeys(named if inductive else named + paths):
            if inductive or x not in self.named:
                parts = [(f"source {x} {i}", e, ["source", paths.index(x), i]) for i, e in enumerate(self.clausal.of(x))]
                offered += parts or [(f"source {x}", x, ["source", paths.index(x)])]
        return offered

    def conjecture(self) -> None:
        """What the source and the sample suggest. Those that a state of the sample breaks are left out."""
        offered = self.predicates(inductive=False)
        owner = self.asks["owner"]
        for init in self.asks["init"] if "#" not in owner else []:
            of, _, name = init.rpartition("::")
            offered += [(f"guard {i}", tree, ["guard", i]) for i, tree in enumerate(projected(self.graph, (of, name)))]
        looks = [(*self.language.look(v), *self.language.sizes(v)) for v in self.sample.states]
        if "#" not in owner:
            rules = laws(self.language, looks, self.policy.terms, self.policy.laws)
            ratios = rational_laws(self.language, self.sample.states, self.policy.terms)
            rules.extend(itertools.islice(ratios, self.policy.laws - len(rules)))
            sequences = sequence_laws(self.language, self.sample.states, looks, self.policy.terms, self.policy.room)
            rules.extend(itertools.islice(sequences, self.policy.laws - len(rules)))
            offered += [(f"law {what}", tree, ["law", what]) for what, tree in rules]
            offered += [(what, tree, ["once", what]) for what, tree in repeats(self.language, self.sample.states, self.policy.marks)]
            for b in self.bounded(looks):
                offered.append((f"bound {b.label}", b.tree, ["bound", b.label]))
                self.looser[f"bound {b.label}"] = b.looser
        for text, tree, _ in offered:
            self.language.trees[text] = tree
        kept = self.true_of([text for text, _, _ in offered], self.sample.states)
        for text, _, source in offered:
            if text in kept:
                self.suggest(text, source)
        self.log.say("conjectures", offered=len(offered), kept=len(self.conjectures))
        self.exclude()

    def suggest(self, text: str, source: Any, cube: Cube | None = None) -> None:
        """One more conjecture. It waits until a failure asks for it, because each clause of a certificate costs the writer time
        in every branch, and one that a proof does not need may have cells of its own."""
        self.conjectures[text] = source
        self.idle.add(text)
        self.clauses.append(Clause(cube or Cube(()), text, ALWAYS, self.round, self.language.instances(cube) if cube else []))

    def awake(self) -> list[Clause]:
        """The clauses that the writer gets. The questions of the search are about single steps, and they assume the others too: a
        clause that needs one of those has a counterexample without it, which asks for it."""
        return [c for c in self.at(self.frame) if c.text not in self.idle]

    def wake(self, state: Any, plain: bool = False) -> bool:
        """Use a conjecture that is false of this state, if there is one. Without a state, use all of the next kind, or with
        `plain` all that a proof mostly needs and that are said of every state. A law ties numbers together, which costs more."""
        texts = [c.text for c in self.clauses if c.dead is None and c.text in self.idle]
        # A bound for every state comes before one that holds only while a part has some value.
        order = {t: (EAGER.index(self.conjectures[t][0]), " while " in str(self.conjectures[t][1])) for t in texts}
        texts.sort(key=order.__getitem__)
        if state is not None:
            true = self.true_of(texts, [state])
            texts = [t for t in texts if t not in true][:1]
        else:
            texts = [t for t in texts if order[t] == order[texts[0]]] if not plain else \
                [c.text for c in self.clauses if c.text in order and self.plain(c) and self.conjectures[c.text][0] != "law"]
        self.idle -= set(texts)
        if texts:
            self.log.say("used", clauses=texts, idle=len(self.idle))
        return bool(texts)

    def block(self, state: Any, level: int, depth: int = 0) -> int | None:
        """A conjecture is in every frame, so one that is false of the state shows that no run gets there."""
        return None if self.wake(state) else super().block(state, level, depth)

    def bounded(self, looks: list[tuple[Any, ...]]) -> list[Bound]:
        p = self.policy
        done = self.budget.run([self.paths["native"] / "request", "numbers", "graph.json", self.name, "numbers.json"], self.dir, QUESTION)
        if done.code or done.killed:
            self.log.say("no-numbers", said=done.said.strip()[-300:])
            return []
        numbers = json.loads((self.dir / "numbers.json").read_text())
        return bounds(self.language, looks, self.starts, numbers, p.few, p.terms, p.chain, p.bounds, p.far)

    def loosen(self, lost: set[str], successor: Any) -> list[str]:
        """The next number for each of these bounds. One that the same step loses too is passed over."""
        rows = {t: self.looser.pop(t, ()) for t in sorted(lost)}
        for b in (b for row in rows.values() for b in row):
            self.language.trees[f"bound {b.label}"] = b.tree
        texts = list(dict.fromkeys(f"bound {b.label}" for row in rows.values() for b in row))
        kept = set(texts) if successor is None else self.true_of(texts, [successor])
        new = []
        for row in rows.values():
            for i, b in enumerate(row):
                text = f"bound {b.label}"
                if text in kept and text not in self.conjectures:
                    self.suggest(text, ["bound", b.label])
                    self.idle.discard(text)  # the one whose place it takes was in use
                    self.looser[text] = row[i + 1:]
                    new.append(text)
                    break
        return new

    def narrow(self, lost: list[Clause], successor: Any) -> list[str]:
        """For each of these that says that something never is: what it says of the states in which that is. Only what holds of the
        successor that has it is offered."""
        new = []
        for c in lost:
            if self.conjectures[c.text][0] != "pair" or len(c.cube.literals) != 1:
                continue
            cubes = {self.language.clause(x): x for x in given(self.language, self.sample, c.cube.literals[0], self.policy.exclusions)}
            texts = [t for t in cubes if t not in self.conjectures and all(o.text != t for o in self.clauses)]
            kept = set(texts) if successor is None else self.true_of(texts, [successor])
            for text in texts:
                if text in kept:
                    self.suggest(text, ["pair", self.shape_of(cubes[text])], cubes[text])
                    new.append(text)
        return new

    def exclude(self) -> None:
        """What no known state shows, except what was tried already."""
        self.looked = len(self.sample.states)
        found = [(self.language.clause(c), c) for c in
                 exclusions(self.language, self.sample, self.policy.pairs, self.policy.exclusions)]
        new = [(text, cube) for text, cube in found if text not in self.conjectures and all(c.text != text for c in self.clauses)]
        for text, cube in new:
            kind = "guarded" if len(cube.literals) == 3 else "pair"
            self.suggest(text, [kind, self.shape_of(cube)], cube)
        self.log.say("exclusions", found=len(found), new=len(new))

    def true_of(self, texts: list[str], states: list[Any]) -> set[str]:
        """The clauses that the evaluator finds true of all these states."""
        if not texts:
            return set()
        graph = self.hint(texts)
        (self.dir / "states.json").write_text(json.dumps(states))
        done = self.budget.run([self.paths["native"] / "request", "judge", graph, self.hint_name, "states.json"], self.dir,
                               min(4 * QUESTION, self.left))
        self.drop(graph)
        said = done.said.splitlines()[len(self.language.invariants):] if not done.code and not done.killed else []
        if len(said) != len(texts):
            self.log.say("unjudged", texts=len(texts), said=done.said.strip()[-300:])
            return set()
        return {t for t, x in zip(texts, said, strict=True) if x == "null"}

    # The writer

    def quick(self, clauses: list[Clause], more: list[str], name: str = "discovery.json") -> Failure | None:
        """The writer goes through all branches in order, and a failure may be behind many that close. So it first gets a little
        time. If that is not enough, single changes of known states are tried. `Slow` says that neither came to an answer."""
        try:
            return self.ask_writer(clauses, name, more, self.policy.leash)
        except Open as e:
            if e.kind != "timeout":
                raise
        self.stopped = False
        for x in self.nearby(clauses, [])["own"]:
            return Failure("nearby", x["why"], None, [], {}, x["state"], x["successor"], x["why"], x["breaks"])
        raise Slow

    def ask_writer(self, clauses: list[Clause], name: str, more: list[str] | None = None, most: float | None = None) -> Failure | None:
        graph = self.hint([c.text for c in clauses])
        for old in (self.dir / name, self.dir / f"{name}.failure"):
            old.unlink(missing_ok=True)
        done = self.budget.run([self.paths["writer"], "graph.json", self.name, graph, self.hint_name, name, *self.options,
                                *(more or [])], self.dir, min(most or self.policy.writer, self.left))
        self.drop(graph)
        if done.code == 0 and not done.killed:
            if name != "ranked.json":
                self.cases = asked(done.said)
            self.log.say("certificate", clauses=len(clauses), cpu=round(done.cpu, 2), kb=(self.dir / name).stat().st_size // 1000)
            return None
        if done.killed:
            self.budget.check()
            self.stopped = True
            raise Open("timeout", f"the writer was stopped at {done.cpu:.0f} CPU s ({done.killed})")
        found = synth.failure(self.dir / f"{name}.failure")
        if found is None:
            raise Open("unsupported", done.said.strip()[-300:])
        if name != "smaller.json":
            self.lost.append(f"{found.phase}: {found.obligation[:160]} ({found.kind}, {found.why or 'no step is known'})")
        return found

    def settle(self, found: Failure, clauses: list[Clause]) -> None:
        """First a conjecture is used that is false of the source state. If there is none, the source has all of them. Then one that
        the step loses is dropped, with every other that is false of the same successor, because no more of them would keep it.
        Without a successor each bound is loosened, because they are the boldest. Anything else has to be strengthened."""
        self.shed = self.idle != set() and found.kind != "start" and self.wake(found.state)
        if self.shed:
            self.rounds += 1
            return
        lost = found.breaks if found.breaks is not None else found.lost
        at = None if lost is None else lost - len(self.language.invariants)
        mine = clauses[at] if at is not None and at >= 0 else None
        whole = [c for c in self.clauses if c.dead is None and c.text in self.conjectures]
        texts = [c.text for c in whole]
        if lost is not None and (mine is None or mine.text not in self.conjectures):
            return super().settle(found, clauses)
        # The writer makes a fact of an equation or a bound, and does not say whose fact was lost.
        false = {mine.text} if mine else set()
        if found.successor is not None:
            false |= set(texts) - self.true_of(texts, [found.successor])
        elif mine is None and found.kind == "no-witness":
            false = {t for t in texts if self.conjectures[t][0] == "bound" or self.conjectures[t][:1] == ["law"]
                     and not self.conjectures[t][1].startswith("equation")}
        if not false:
            return super().settle(found, clauses)
        gone = [c for c in whole if c.text in false]
        for c in gone:
            c.dead = "lost"
        self.shed = True
        self.rounds += 1  # there are only so many conjectures, so this ends. Rounds are for what has to be found
        self.log.say("dropped", clauses=sorted(false), looser=self.loosen(false, found.successor), narrower=self.narrow(gone, found.successor),
                     phase=found.phase, why=found.why)

    def turn(self) -> None:
        self.round += 1
        self.budget.check()
        if self.round > self.rounds:
            raise Exhausted(f"{self.rounds} rounds")
        if self.budget.cpu >= self.until:
            raise Open("budget", "this way to split used its share")

    def close(self, more: list[str], name: str = "discovery.json") -> list[Clause]:
        """Clauses with which the writer makes a certificate with these options."""
        while True:
            self.turn()
            clauses = self.awake()
            try:
                found = self.ask_writer(clauses, name, more) if self.patient else self.quick(clauses, more, name)
            except Slow:
                # What is missing is not known, and with too little to go on the writer takes the longest.
                if self.wake(None, plain=True):
                    self.rounds += 1
                    continue
                self.patient = True
                found = self.ask_writer(clauses, name, more)
            self.patient = False
            if found is None:
                return clauses
            self.settle(found, clauses)
            if self.conjectures and len(self.sample.states) > self.looked:
                self.exclude()  # a state that was learned can be of a kind that the sample did not have
            # Without a conjecture the frames stay what they were, only wider, so nothing moves on.
            if not self.shed and self.round > 1:
                self.push()

    # Stages

    def set_ways(self, ways: list[dict[str, int]]) -> None:
        """Keep split indices in the trail relative to the order in effect."""
        if ways != self.ways:
            self.ways = ways
            self.trail.append(["ways", [words(x) for x in ways]])

    def begin(self, way: int) -> None:
        """A way to treat numbers, from nothing, with its share of the time that is left."""
        self.reset()
        self.until = self.budget.cpu + self.budget.left / (len(self.ways) - way)
        self.use(way)
        self.random = random.Random(self.policy.seed)
        self.log.say("split", options=self.options)

    def nominated(self) -> bool:
        """Try the source's induction argument. Keep room for checked arithmetic on unbounded integers.
        Every assertion remains a goal, including on successors that the state constraints exclude."""
        if not self.asks["inductive"] or self.asks["inductive"] == self.named:
            return False
        predicates = self.predicates(inductive=True)
        if not predicates:
            return False
        # The writer reads left to right. Whole predicates can already bound a field, so let them
        # subsume loose bounds. Put both before the distributed clauses so a sum can become a fact.
        candidates = [item for item in predicates if isinstance(item[1], str)]
        w = self.language
        looks = [(*w.look(v), *w.sizes(v)) for v in self.sample.states]
        for b in self.bounded(looks):
            if " while " not in b.label and "+" not in b.label:
                wide = b.looser[-1] if b.looser else b
                candidates.append((f"bound {wide.label}", wide.tree, ["bound", wide.label]))
        candidates.extend(item for item in predicates if not isinstance(item[1], str))
        if len(candidates) > self.policy.clauses:
            return False
        # A key or a value stored by name often needs the same case split in
        # several predicates. Try the existing name split once, up front.
        ordinary = self.ways
        if len(ordinary) > 1 and any(fixed and 1 < size <= ordinary[0]["cap"] for size, fixed in self.parts.numbers):
            self.set_ways([ordinary[1], ordinary[0], *ordinary[2:]])
        for way in range(len(self.ways)):
            last = way == len(self.ways) - 1
            result = self.try_basis(candidates, way, None if last else self.policy.leash)
            if result == "closed":
                return True
            if result in ("cti", "start"):
                break
        self.set_ways(ordinary)
        return False

    def compact(self) -> bool:
        """Try a small set of laws in place of assuming the assertions as well. The writer still has to derive every
        assertion of graph.json from these laws. On any failure resume with the declared predicates."""
        w, policy = self.language, self.policy
        try:
            rules = phases(w, self.sample.states, policy.terms, policy.laws)
            if not rules and "seq" in self.ways[0]:
                rules = windows(w, self.graph, self.sample.states, self.starts, self.ways[0]["seq"], policy.terms)
            if not rules and len(w.rationals) > 1 and "#" not in w.owner:
                ratios = rational_laws(w, self.sample.states, policy.terms)
                rules = list(itertools.islice(ratios, policy.laws))
        except Unsupported:
            return False
        if not rules or len(rules) > min(policy.laws, policy.clauses):
            return False
        return self.try_basis([(name, node, ["law", name]) for name, node in rules], 0) == "closed"

    def try_basis(self, candidates: list[tuple[str, Any, Any]], way: int, most: float | None = None) -> str:
        """The writer checks this set in place of the declared invariants, then derives the declarations from it."""
        self.begin(way)
        w = self.language
        declared, w.invariants = w.invariants, []
        for name, node, origin in candidates:
            w.trees[name] = node
            self.suggest(name, origin)
        self.idle.clear()
        try:
            self.turn()
            found = self.ask_writer(self.awake(), "discovery.json", most=most)
            result = "closed" if found is None else found.kind
        except Open as e:
            result = e.kind
            self.log.say("open", kind=e.kind, detail=e.detail)
        self.trail.append(["compact", result])
        if result != "closed":
            w.invariants = declared
        return result

    def declared(self) -> tuple[bool, dict[int, Open]]:
        """The declared invariants alone in every way, because most of what else holds only makes a proof longer. A counterexample to
        induction says that the invariant is too weak, and then no other way helps. Gives whether one closes, and those that cannot."""
        never: dict[int, Open] = {}
        slow: list[int] = []
        # The writer gets its whole time only when a little of it has settled no way.
        for way, patient in itertools.chain(((w, False) for w in range(len(self.ways))), ((w, True) for w in slow)):
            self.begin(way)
            try:
                self.turn()
                found = self.ask_writer([], "discovery.json") if patient else self.quick([], [])
                if found is not None and (found.kind == "start" or found.kind == "unsupported" and found.phase != "step"):
                    raise Open(found.kind, f"{found.phase}: {found.obligation[:200]}")
            except Open as e:
                self.trail.append(["declared", way, e.kind])
                self.log.say("open", kind=e.kind, detail=e.detail)
                never[way] = e
                continue
            except Slow:
                self.trail.append(["declared", way, "slow"])
                slow.append(way)
                continue
            self.trail.append(["declared", way, "closed" if found is None else found.kind])
            if found is None:
                return True, never
            if found.kind == "cti":
                break
        return False, never

    def strengthen(self) -> list[Clause]:
        """More than the declared invariants: conjectures, and then the search alone. If only time was missing in the way before, this
        one goes on with the same candidates. What a step refuted there it refutes here too."""
        if self.stuck:
            self.clauses, self.conjectures, self.looser, self.idle, self.looked, self.frame, self.patient = self.stuck
        else:
            self.conjecture()
        for conjectures in (True, False):
            if not conjectures:
                self.reset()
            elif not self.conjectures:
                continue
            try:
                clauses = self.close([])
            except Open as e:
                self.trail.append(["strengthen", conjectures, e.kind])
                self.log.say("gave-up", conjectures=conjectures, kind=e.kind, detail=e.detail)
                if conjectures:
                    # A split can run out between rounds too. Keep its frame and candidates, never a
                    # verdict. The next split checks them again, on a short leash unless that already failed.
                    self.stuck = None
                    if self.patient or e.kind == "budget":
                        self.stuck = (self.clauses, self.conjectures, self.looser, self.idle, self.looked, self.frame, self.patient)
                if not conjectures or e.kind == "budget":
                    raise
            else:
                self.trail.append(["strengthen", conjectures, "closed"])
                return clauses
        raise AssertionError("unreachable")

    def cover(self) -> tuple[list[Clause], list[str]]:
        """The most of step properties and refinements that the writer closes. Clauses may be added on the way. The rule for
        refinements is for a model without step properties or with a proof of them, so they are never claimed without those."""
        steps, maps = self.asks["steps"], self.asks["maps"]
        parts = ([f"edges={steps}"] if steps is not None else []) + ([f"maps={maps}"] if maps is not None else [])
        alone = [x for x in parts if x.startswith("edges=") or all(k != "step_properties" for k, _ in self.omitted)]
        for more in ([parts] if len(parts) == 2 else []) + [[x] for x in alone]:
            for way in range(self.way, len(self.ways)):
                before, idle, at = [(c, c.dead) for c in self.clauses], set(self.idle), self.way
                self.use(way)
                # The numbers of an image are listed only in the last way.
                image = [f"images={self.ways[way]['cap'] if way == len(self.ways) - 1 else 1}"] if any("maps=" in x for x in more) else []
                try:
                    clauses = self.close(more + image)
                except Exhausted:
                    self.use(at)
                    raise
                except Open as e:
                    self.use(at)
                    self.trail.append(["cover", [x.split("=")[0] for x in more], way, e.kind])
                    self.log.say("uncovered", parts=more, way=way, kind=e.kind, detail=e.detail)
                    self.clauses, self.idle, self.stopped = [c for c, _ in before], idle, False
                    for c, dead in before:
                        c.dead = dead
                else:
                    self.trail.append(["cover", [x.split("=")[0] for x in more], way, "closed"])
                    return clauses, more + image
        return self.awake(), []

    def use(self, way: int) -> None:
        self.way, self.options = way, words(self.ways[way]) + self.observed

    def unlisted(self, clauses: list[Clause], more: list[str], ranks: list[dict[str, Any]]) -> None:
        """Take back what is listed of the numbers, one after the other, unless the certificate needs it. What fails without it
        stays in the receipt. A ranking has a certificate of its own, so then all stays as it is."""
        if ranks:
            return
        now, changed = self.ways[self.way], True
        while changed:  # a number that is copied into another can be made whole only after that one
            changed = False
            for what in dict(fewer(now, self.parts)):
                less = dict(fewer(now, self.parts))[what]
                kept, self.options = self.options, words(less) + self.observed
                try:
                    found = self.ask_writer(clauses, "smaller.json", more)
                    why = None if found is None else [found.phase, found.kind]
                except Open as e:
                    why = ["-", e.kind]
                except Exhausted:
                    self.options = kept
                    raise
                if why is None:
                    now, changed = less, True
                    self.needs.pop(what, None)
                else:
                    self.options, self.needs[what] = kept, why
                self.trail.append(["unlisted", what, why])

    def plain(self, clause: Clause) -> bool:
        """A candidate that is said of every state, and not for one case of another part. What the search finds excludes cases."""
        kind, *what = self.conjectures.get(clause.text, ["cti"])
        return kind in ("source", "guard", "once", "law") or kind == "bound" and " while " not in what[0]

    def without(self, gone: set[str], clauses: list[Clause], more: list[str], chained: bool, until: float) -> list[Clause] | None:
        """What is left without these clauses, if the writer closes it. `chained` also leaves out what a step loses then."""
        clauses = [c for c in clauses if c.text not in gone]
        while self.budget.cpu < until:
            try:
                found = self.ask_writer(clauses, "smaller.json", more)
            except (Open, Exhausted):
                return None
            if found is None:
                return clauses
            lost = found.breaks if found.breaks is not None else found.lost
            at = -1 if lost is None else lost - len(self.language.invariants)
            if not chained or at < 0:
                return None
            clauses = clauses[:at] + clauses[at + 1:]
        return None

    def fewer_(self, clauses: list[Clause], more: list[str], ranks: list[dict[str, Any]]) -> list[Clause]:
        """Leave out what the certificate does not need, up to half of the time that is left: halves first, then one by one, and
        then each with those that hold only because of it, so that a chain does not stay for its own sake. The plain candidates
        go last. So a bound of a number stays, and not the same bound once for each value of another part. A ranking may need
        any of them, so then all stay."""
        if ranks:
            return clauses
        until = self.budget.cpu + self.left / 2
        for chained in (False, True):
            for plain in (False, True):
                some = [c for c in clauses if self.plain(c) == plain]
                size = 1 if chained else len(some)
                while size >= 1:
                    for at in range(0, len(some), size):
                        gone = {c.text for c in some[at:at + size]} & {c.text for c in clauses}
                        less = self.without(gone, clauses, more, chained, until) if gone else None
                        clauses = clauses if less is None else less
                    some = [c for c in clauses if self.plain(c) == plain]
                    size //= 2
        return clauses

    def ranks(self, clauses: list[Clause]) -> list[dict[str, Any]]:
        """The rankings that the writer of `v11_rank` closes with this invariant."""
        if not self.asks["ranks"]:
            return []
        # Without step or refinement requests, cover leaves the safety certificate and its inputs untouched.
        # Even a failed attempt to cover more can replace or remove the file.
        certificate = "discovery.json"
        if self.asks["steps"] is not None or self.asks["maps"] is not None:
            certificate = "ranked.json"
            if self.ask_writer(clauses, certificate) is not None:
                return []
        graph, found = self.hint([c.text for c in clauses]), []
        for r in self.asks["ranks"]:
            done = self.budget.run([self.paths["ranker"], "graph.json", self.name, graph, self.hint_name, certificate, r["index"],
                                    "rank.json", *self.options], self.dir, min(self.policy.writer, self.left))
            self.trail.append(["rank", r["index"], done.code == 0 and not done.killed])
            if self.trail[-1][-1]:
                found.append(r)
        self.drop(graph)
        return found

    def propose(self) -> Proposal:
        self.load()
        self.divide()
        done, never = (True, {}) if self.nominated() or self.compact() else self.declared()
        self.stuck: tuple[Any, ...] | None = None
        for way in [] if done else range(len(self.ways)):
            if way in never:
                continue
            self.begin(way)
            try:
                self.strengthen()
                done = True
                break
            except Open as e:
                self.trail.append(["open", way, e.kind])
                self.log.say("open", kind=e.kind, detail=e.detail)
                never[way] = e
        if not done:
            raise never[min(never)]
        self.until = self.policy.discovery
        # From here on there is a certificate. What follows can only make it say more or cost less.
        clauses, more, ranks = self.awake(), [], []
        try:
            clauses, more = self.cover()
            ranks = self.ranks(clauses)
            self.unlisted(clauses, more, ranks)
            clauses = self.fewer_(clauses, more, ranks)
        except Exhausted as e:
            self.trail.append(["stopped"])
            self.log.say("stopped", by=str(e), clauses=len(clauses), parts=more, ranks=len(ranks))
        return self.result(clauses, more, ranks)

    def domains(self) -> list[str]:
        """Suggest domains for wide fields, changing map keys and sequences that outgrow the slots.
        A missing value at a start or step must still fail the ordinary domain obligation."""
        w = self.language
        wide = {tuple(path) for path in self.asks["wide"]}
        if not wide and not self.asks["hasMaps"] and self.numbers["length"] <= self.policy.room:
            return []
        domains: list[tuple[tuple[int, ...], list[Value]]] = []
        most = self.policy.most

        def offer(path: tuple[int, ...], values: list[Value], width: int) -> None:
            self.asks["listed"] = max(self.asks["listed"], width)
            domains.append((path, values))

        def visit(t: Type, samples: list[Value], path: tuple[int, ...]) -> None:
            # Map values share one layout, below the optional entries at the map itself.
            if t[0] == MAP:
                keys: dict[object, Value] = {}
                values = []
                for row in samples:
                    for entry in row:
                        key, value = entry["a"]
                        if len(keys) <= most:
                            keys.setdefault(frozen(key), entry)
                        values.append(value)
                # A later start can supply a new key or omit a key shared by the sampled starts.
                shortest, initial = self.initial_maps.get(path, (len(keys), []))
                for entry in initial:
                    key, value = entry["a"]
                    if frozen(key) not in keys:
                        keys[frozen(key)] = entry
                        values.append(value)
                if len(keys) <= most and (shortest < len(keys) or any(len(row) != len(keys) for row in samples)):
                    offer(path, list(keys.values()), len(keys))
                visit(t[2], values, (*path, 0))
                return
            if t[0] == SEQ and samples:
                word = max(samples, key=len)
                if self.policy.room < len(word) < most and all(row == word[:len(row)] for row in samples):
                    # The element domain stays at path. Its child describes a whole prefix family.
                    offer((*path, 0), [word], len(word) + 1)
                    return
            if path in wide:
                seen: dict[object, Value] = {}
                for v in samples:
                    for x in v if t[0] in (SET, SEQ) else [v]:
                        seen[frozen(x)] = x
                        if len(seen) > most:
                            raise Open("unsupported", f"a part of the state has more than {most} observed values")
                if not seen:
                    raise Open("unsupported", "no observed values for a part of the state")
                domain = list(seen.values())
                if t[0] == RAT:
                    domain = rational_grid(domain, most)
                offer(path, domain, len(domain))
            elif t[0] == TUPLE or t[0] == DATA and w.decls[t[1]]["kind"] == "struct":
                fields = t[1] if t[0] == TUPLE else [u for _, u in w.fields(t[1])]
                for i, u in enumerate(fields):
                    visit(u, [v["a"][i] for v in samples], (*path, i))

        visit(w.state, self.sample.states, ())
        return ["observed=" + json.dumps(domains, separators=(",", ":"))] if domains else []

    def divide(self) -> None:
        """What the state has of numbers, and the ways to treat them."""
        self.observed = self.domains()
        common = layout(self.asks, self.numbers, self.policy)
        done = self.budget.run([self.paths["native"] / "request", "parts", "graph.json", self.name, "parts.json", *words(common), *self.observed],
                               self.dir, QUESTION)
        if done.killed:
            raise Open("timeout", f"the numbers of the state were stopped by a limit of {done.killed}")
        if done.code:
            raise Open("unsupported", done.said.strip()[-300:])
        found = json.loads((self.dir / "parts.json").read_text())
        self.parts = Parts(tuple((size, fixed) for size, fixed in found["numbers"]), found["drawn"])
        self.set_ways(splits(common, self.parts))

    def treated(self) -> dict[str, Any]:
        """For the receipt: how each number with a range is treated, and what fails if its values are not listed."""
        single = next(int(x.split("=")[1]) for x in self.options if x.startswith("single="))
        drawn = dict(taken="one by one" if "drawn=0" in self.options else "whole", without=self.needs.get("drawn"))
        return dict(numbers=[dict(values=size, listed=bool(single >> i & 1), without=self.needs.get(str(i)))
                             for i, (size, _) in enumerate(self.parts.numbers)],
                    drawn=drawn if self.parts.drawn else None, cases=self.cases)

    def result(self, clauses: list[Clause], more: list[str], ranks: list[dict[str, Any]]) -> Proposal:
        covered = {"step_properties" if x.startswith("edges=") else "refines" for x in more}
        left = [(k, i) for k, i in self.omitted if k not in covered]
        best = min(ranks, key=lambda r: len(r["open"]), default=None)
        ranked = best is not None and len(best["open"]) < len(left)
        if ranked:
            more, covers, open_ = [], [f"ranking {best['index']}"], [(k, i) for k, i in best["open"]]
        else:
            covers, open_ = sorted(covered), left
        invariants = [self.conjectures[c.text] if c.text in self.conjectures else ["cti", self.shape_of(c.cube)] for c in clauses]
        strategy = dict(policy=DIGEST, options=self.options, trail=self.trail, covers=covers, invariants=invariants, **self.treated())
        return Proposal(model=self.name, hint=self.hint_name, hint_graph=self.extended([c.text for c in clauses]),
                        options=self.options + more, claim="ranking" if ranked else "safety", ranking=best["index"] if ranked else None,
                        # The semantics of the states leaves the requests out, also if the claim has them.
                        exclusions=self.excluded(self.omitted if ranked else left), constraints=listed(self.asks["constraints"]),
                        open=listed(open_), covers=covers, strategy=strategy)


def asked(said: str) -> dict[str, dict[str, int]]:
    """What the writer says of a certificate: for each phase how often it compares a sum of numbers, how often it splits a number of
    the state into its values, and how often it splits a cell that the state does not have."""
    found: dict[str, dict[str, int]] = {}
    for line in said.splitlines():
        if line.startswith("asked\t"):
            _, phase, *counts = line.split("\t")
            old = found.setdefault(phase, dict(compared=0, values=0, new=0))
            for k, n in zip(old, counts, strict=True):
                old[k] += int(n)
    return found


def treatment(strategy: dict[str, Any]) -> dict[str, str]:
    """Two fields of the receipt: which numbers have their values listed and what fails without, and what each phase of the proof does
    with numbers."""
    alone = [x for x in strategy["numbers"] if x["listed"]]
    why = sorted({":".join(x["without"]) for x in alone if x["without"]})
    numbers = f"{len(strategy['numbers']) - len(alone)} whole, {len(alone)} listed" + (f" ({', '.join(why)})" if why else "")
    if drawn := strategy["drawn"]:
        numbers += f", drawn {drawn['taken']}" + (f" ({':'.join(drawn['without'])})" if drawn["without"] else "")
    cases = [f"{phase}=" + ("values" if n["values"] else "compared" if n["compared"] else "whole")
             for phase, n in strategy["cases"].items()]
    return dict(numbers=numbers, cases=" ".join(cases) or "-")


def prover(proposal: Proposal, request: Request) -> type:
    """The model of `prove.py`, or that of `rank.py`, which takes its two graphs from here and not from a file."""
    base = rank["Ranking"] if proposal.claim == "ranking" else prove["Model"]

    class Proof(base):  # type: ignore[misc, valid-type]
        # Only the kernel needs the value. Compiling a broad tree to executable code can
        # exhaust the compiler's recursion depth even when every branch is short.
        step_decl = "noncomputable " + base.step_decl

        def graph(self, name: str, *adds: str, more: str = "") -> None:
            if name == "graph.json":
                (self.dir / name).write_bytes(request.graph)
            else:
                (self.dir / f"{name}.json").write_text(json.dumps(proposal.hint_graph))

    return Proof


def final(request: Request, proposal: Proposal, paths: dict[str, Path], out: Path,
          policy: Policy = POLICY) -> tuple[dict[str, Any], dict[str, tuple[float, float]]]:
    """Prove and audit a proposal. Gives the record, and the CPU seconds and peak MB of each process."""
    out.mkdir(parents=True)
    base = prover(proposal, request)
    # `prove.py` reads SAMPLE and JOBS from the environment. A proposal has every piece checked, one after the other, whatever
    # they say. `Watch` holds the CPU time, and a limit in wall time says nothing on a busy machine.
    for module in (prove["Model"], rank["Ranking"].__mro__[1]):
        module.run.__globals__.update(SAMPLE=0, JOBS=1, SECONDS=36000)
    row = dict(entry="request.spock", adds="-", model=request.model, exclusions=proposal.exclusions, open=proposal.open,
               constraints=proposal.constraints, states="-", hint=f"proposal::{proposal.hint}", options=" ".join(proposal.options),
               each=str(policy.each), ranking=str(proposal.ranking))
    model = base(row, {**paths, "out": out})
    with Watch(policy.proof, policy.memory) as watch:
        record = model.attempt()
    done = "ranked" if proposal.claim == "ranking" else "safe"
    if record["outcome"] == done and watch.killed:
        raise ValueError("a proof passed although a process of it was killed")
    record["detail"] = f"budget: {watch.killed} ({record['detail']})" if watch.killed else record["detail"]
    if record["outcome"] == done:
        lines = (model.dir / "ProofAudit.log").read_text().splitlines()
        missing = [x for x in AUDIT if x not in lines]
        if done == "ranked":  # the audit of the ranking repeats those lines and has one of its own
            ranking = (model.dir / "RankProofAudit.log").read_text().splitlines()
            missing += [x for x in (*AUDIT, "RANKED result") if x not in ranking]
        record["outcome"] = "open" if missing else "safe"
        record["detail"] = f"the audit does not say {missing[0]!r}" if missing else " | ".join(x for x in lines if x.strip())
    return record, model.costs


def attempt(request: Request, paths: dict[str, Path], name: str, prove_it: bool = True, policy: Policy = POLICY) -> dict[str, Any]:
    """One request, from its graph to a receipt. `name` is only the directory."""
    out = paths["out"] / name
    out.mkdir(parents=True)
    receipt: dict[str, Any] = dict(model=name, graph=request.digest[:16], kind="-", detail="-",
                                   policy=DIGEST[:16] if policy == POLICY else "changed", library=library(paths["build"])[:16])
    auto, proposal = None, None
    _proposing.out = str(out) + os.sep
    try:
        auto = Auto(request, {**paths, "out": out}, policy)
        auto.read()
        if not prove_it and "keyReplay" in auto.asks:
            # The command's request reader recognizes a deferred map proof.
            # It needs no sample, conjectured predicates or writer options.
            (out / "proposal.json").write_text(json.dumps({"keyReplay": auto.asks["keyReplay"]}))
            receipt.update(outcome="proposed", scope="full", claim="safety",
                           discovery_cpu_s=f"{auto.budget.cpu:.1f}", peak_mb=f"{auto.budget.peak:.0f}")
            return receipt
        proposal = auto.propose()
        (out / "proposal.json").write_text(json.dumps(asdict(proposal)))
        receipt.update(outcome="proposed", scope="full" if proposal.open == "-" else f"projected {proposal.open}",
                       claim=proposal.claim, covers=" ".join(proposal.covers) or "-", split=" ".join(proposal.options),
                       **treatment(proposal.strategy),
                       invariants=len(proposal.strategy["invariants"]),
                       origins=origins(proposal, len(auto.named) if auto.language.invariants else 0))
    except Open as e:
        receipt.update(outcome="open", kind=e.kind, detail=e.detail)
    except OSError as e:
        if e.errno != errno.E2BIG:
            raise
        receipt.update(outcome="open", kind="unsupported", detail="writer arguments exceed the system size limit")
    except Unsupported as e:
        receipt.update(outcome="open", kind="language", detail=str(e))
    except Exhausted as e:
        receipt.update(outcome="open", kind="budget", detail=f"discovery stopped at its limit of {e}")
    except Violation as e:
        try:
            receipt.update(synth.refute(auto, e.trace))
        except RuntimeError as crash:  # a run that the kernel did not replay refutes nothing
            receipt.update(outcome="open", kind="replay", detail=f"a run of {len(e.trace)} states fails, and its replay stopped: "
                           + " ".join(str(crash).split())[:200])
        except Exhausted as spent:
            receipt.update(outcome="open", kind="budget", detail=f"a run of {len(e.trace)} states fails, and its replay stopped at the "
                           f"limit of {spent}")
    finally:
        _proposing.out = None
    if auto is not None:
        # No option of the policy lets the writer pin a value, so a receipt that says otherwise is of another policy.
        receipt.update(first_failed=auto.lost[0] if auto.lost else "-", last_failed=auto.lost[-1] if auto.lost else "-")
        receipt.update(pinned="yes" if any(x.startswith("pin=") for x in auto.options) else "no",
                       sample=len(auto.sample.states) if hasattr(auto, "sample") else 0,
                       sample_all="yes" if auto.closed else "no", sample_cut="yes" if auto.cut else "no",
                       rounds=auto.round, discovery_cpu_s=f"{auto.budget.cpu:.1f}", peak_mb=f"{auto.budget.peak:.0f}")
        (out / "strategy.json").write_text(json.dumps(proposal.strategy if proposal else dict(policy=DIGEST, trail=auto.trail)))
    if proposal is not None and prove_it:
        record, costs = final(request, proposal, paths, out / "proof", policy)
        audit = sum(seconds for name, (seconds, _) in costs.items() if name.endswith("ProofAudit"))
        receipt.update(outcome=record["outcome"], replay_cpu_s=f"{float(record['cpu_s']) - audit:.1f}", audit_cpu_s=f"{audit:.1f}",
                       peak_mb=record["peak_mb"], detail=record["detail"],
                       kind="-" if record["outcome"] == "safe" else "proof")
    return receipt


def library(build: Path) -> str:
    """The digest of the Lean sources that this library was compiled from. The programs and the proofs are built on it."""
    h, source = hashlib.sha256(), build / "src"
    for name in sorted(p.relative_to(source).as_posix() for p in source.rglob("*.lean")):
        h.update(f"{name}\0".encode() + (source / name).read_bytes() + b"\0")
    return h.hexdigest()


def graph_of(dump: Path, file: Path) -> bytes:
    """The graph of a source with what it imports. The loader finds the imports of an entry below a directory with a name."""
    file = file.resolve()
    done = subprocess.run([dump, f"{file.parent.name}/{file.name}"], cwd=file.parent.parent, capture_output=True, timeout=90)
    if done.returncode:
        raise SystemExit(f"{file}: {done.stderr.decode()[:300]}")
    return done.stdout


def setting(argv: list[str]) -> dict[str, Path]:
    paths = {k: Path(x).resolve() for k, x in zip(("build", "out", "lean", "dump", "native"), argv, strict=True)}
    return {**paths, "writer": paths["native"] / "symhint", "ranker": paths["native"] / "rankhint"}


def table(path: Path, receipts: list[dict[str, Any]]) -> None:
    with path.open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n", extrasaction="ignore", restval="-")
        writer.writeheader()
        writer.writerows({k: " ".join(str(v).split()) for k, v in r.items()} for r in receipts)


def main() -> None:
    paths = setting(sys.argv[1:6])
    paths["out"].mkdir(parents=True, exist_ok=True)
    receipts = []
    for item in sys.argv[6:]:
        file, _, model = item.rpartition("::")
        begin = time.monotonic()
        source = Path(file).resolve()
        receipts.append(attempt(Request(graph_of(paths["dump"], source), model), paths, f"{source.stem}_{model}"))
        table(paths["out"] / "results.tsv", receipts)
        print(*(f"{k}={receipts[-1].get(k, '-')}" for k in FIELDS), f"wall={time.monotonic() - begin:.0f}s", flush=True)
    raise SystemExit(any(r["outcome"] != "safe" for r in receipts))


if __name__ == "__main__":
    main()

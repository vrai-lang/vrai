"""Propose the invariants that a model lacks, from counterexamples to induction. Untrusted.

    python3 -B synth.py BUILD OUT LEAN DUMP NATIVE [seed=N] FILE::MODEL ...

NATIVE holds the two programs of `native.py`. For each model a row of `../targets.tsv` or `../open.tsv` gives the claim. Its
`hint` column is dropped before anything runs, so no template and no invariant that somebody wrote for a proof is read.

Discovery starts from the invariants that the model declares. Each round gives the clauses of the last frame to the unchanged
writer. Its failure report names the first branch that it cannot close, with a counterexample to induction (CTI) if a short
search finds one. The CTI becomes an obligation: show that no run gets to that state within the frames. Frame 0 is the set
of starts, and each predecessor is an obligation one frame earlier.

- A run that gets to the CTI kills the clause that it breaks. If it breaks the model itself, the whole run is replayed from its
  start, and only such a run is a violation.
- Otherwise the state is generalized to a cube and its negation becomes a clause: no start is in the cube, no known
  reachable state is, and every step from the frame before keeps the clause.
- A search that gives up leaves the model open, with the reason. It never says that the state is unreachable.

The set of clauses is a proposal. `final` writes it as an ordinary hint and gives it to `../prove.py`, which has the kernel check the
certificate and `SymAudit` audit the proof. Nothing that happened here is an argument there.
"""
import csv
import hashlib
import json
import math
import os
import random
import runpy
import shutil
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from language import TRUE, FALSE, BOOL, INT, NAT, RANGE, Cube, Language, Literal, Sample, Shades, Unsupported, frozen, matches, shown  # noqa: E402
from limits import CLAUSES, DISCOVERY_CPU, MEMORY, REPLAY_CPU, ROUNDS, Budget, Exhausted, Watch, now, spent_here  # noqa: E402

SYM = HERE.parent
prove = runpy.run_path(str(SYM / "prove.py"))
STATES = 2000  # reachable states that are kept, as many as a finite closure may have
FURTHER = 100  # states that are looked at after one that is new
ORDERS = 24  # orders in which literals are dropped
OFFERS = 6  # cubes that one question asks about
QUESTION = 30.0  # CPU seconds for one question
WRITER = 60.0  # CPU seconds for the writer in one round
NEARBY = 600  # states next to known ones that one search looks at
SLOW = 60.0  # CPU seconds for one question about a model on which the writer is stopped
DEEP = 16  # obligations that may wait for each other
TRIES = 12  # clauses that are tried for one obligation
GENERATOR = ("synth.py", "language.py", "limits.py", "Probe.lean")


# What the unchanged audit prints for a proof with the standard axioms, no hint module and no closure of a search.
AUDIT = ("AUDIT result: axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0", "HINTS result: 0/0",
         "SYMBOLIC result: closures 0")
WITHHELD = (str(SYM / "templates") + os.sep, str(SYM / "hints") + os.sep)
_discovering = threading.local()


def _withhold(event: str, args: tuple[Any, ...]) -> None:
    """While a model is in discovery nothing here opens a template or a hint. The programs only get files of its directory."""
    if event == "open" and getattr(_discovering, "on", False) and isinstance(args[0], (str, os.PathLike)):
        if os.path.abspath(os.fspath(args[0])).startswith(WITHHELD):
            raise PermissionError(f"withheld from discovery: {args[0]}")


sys.addaudithook(_withhold)


class Open(Exception):
    """There is no proposal. `kind` says why, and never that the model is wrong."""

    def __init__(self, kind: str, detail: str) -> None:
        super().__init__(f"{kind}: {detail}")
        self.kind, self.detail = kind, detail


class Violation(Exception):
    """A run from an admitted start to a state that fails a check of the model."""

    def __init__(self, trace: list[Any]) -> None:
        super().__init__(f"{len(trace)} states")
        self.trace = trace


@dataclass
class Clause:
    cube: Cube
    text: str
    level: int  # the last frame that has it
    born: int
    instances: list[tuple[Literal, ...]]
    dead: str | None = None


@dataclass
class Failure:
    """What the writer said of the first branch that it could not close."""
    phase: str
    obligation: str
    lost: int | None  # the invariant of the hint
    branch: list[str]
    cells: dict[str, Any]
    state: Any
    successor: Any
    why: str | None
    breaks: int | None

    @property
    def kind(self) -> str:
        """`cti` is a concrete failure of induction. The others are about the search, not about the invariant."""
        if self.state is not None:
            return "cti"
        if self.phase in ("start", "table", "image", "opened"):
            return "start"
        said = self.obligation
        if said.startswith("stuck") or any(x in said for x in ("no rule", "without a cell", "has no term", "does not apply",
                                                                "may fault", "fuel", "unused")):
            return "unsupported"
        return "no-witness"


def failure(path: Path) -> Failure | None:
    """The report beside a certificate that was not made. It must not claim to refute the model."""
    if not path.exists():
        return None
    j = json.loads(path.read_text())
    if j["refutes_model"] is not False:
        raise ValueError("the writer refutes no model")
    cti, lost = j["cti"] or {}, j["lost"]
    breaks = cti.get("breaks")
    return Failure(j["phase"], j["obligation"], lost and lost["invariant"], j["branch"], cti.get("cells", {}),
                   cti.get("state"), cti.get("successor"), cti.get("why"), breaks and breaks["invariant"])


@dataclass
class Log:
    path: Path
    counts: dict[str, int] = field(default_factory=dict)

    def say(self, what: str, **more: Any) -> None:
        self.counts[what] = self.counts.get(what, 0) + 1
        with self.path.open("a") as f:
            f.write(json.dumps({"event": what, **more}) + "\n")


def generator() -> str:
    """One digest for everything that decides what is proposed."""
    h = hashlib.sha256()
    for name in GENERATOR:
        h.update(f"{name}\0".encode() + (HERE / name).read_bytes() + b"\0")
    return h.hexdigest()


DIGEST = generator()  # of the files that this process runs, whatever happens to them later


def bare(row: dict[str, str]) -> dict[str, str]:
    """The claim of a row without its hint. Discovery and the final proof never see the column."""
    return {**row, "hint": "-"}


class Synth:
    """Discovery for one model, in the directory of its `Model`."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path], seed: int = 1, *, rounds: int = ROUNDS,
                 clauses: int = CLAUSES, cpu: float = DISCOVERY_CPU, memory: float = MEMORY, states: int = STATES,
                 text: str | None = None) -> None:
        self.row, self.paths, self.seed = bare(row), paths, seed
        self.rounds, self.most, self.limit = rounds, clauses, states
        self.budget = Budget(cpu, memory)
        self.random = random.Random(seed)
        self.model = prove["Model"](self.row, paths)
        self.dir: Path = self.model.dir
        self.log = Log(self.dir / "log.jsonl")
        self.name = row["model"]
        self.source = text or (prove["ROOT"] / row["entry"]).read_text()
        self.adds = "" if row["adds"] == "-" else (SYM / row["adds"]).read_text()
        if text is None and not self.adds:
            self.model.graph("graph.json")  # with the check of its pinned digest
        else:
            self.model.source("graph", "\n".join([self.source, self.adds]))
        self.options = [] if row["options"] == "-" else row["options"].split()
        self.clauses: list[Clause] = []
        self.frame, self.round, self.asked = 1, 0, 0
        self.stopped = False  # the writer reached its limit, so others look for counterexamples
        self.met: list[Any] = []  # states of counterexamples, which are good places to look for more
        self.digest = hashlib.sha256((self.dir / "graph.json").read_bytes()).hexdigest()
        self.log.say("begin", model=prove["named"](row), seed=seed, graph=self.digest, generator=DIGEST, at=now(),
                     limits=dict(rounds=rounds, clauses=clauses, cpu=cpu, memory=memory, states=states, workers=1))

    # The programs

    def probe(self, *args: object, most: float = QUESTION) -> Any:
        return self.budget.run([self.paths["native"] / "probe", *args], self.dir, most)

    def load(self) -> None:
        """The language of the state, and a sample of the reachable states."""
        done = self.probe("types", "graph.json", self.name, "types.json")
        if done.code:
            raise Open("unsupported", done.said.strip()[-300:])
        done = self.probe("reach", "graph.json", self.name, "reach.json", self.limit, max(1, self.limit // 2), self.seed, most=60)
        if done.killed:
            self.budget.check()
            raise Open("budget" if done.killed == "memory" else "timeout", f"the search for reachable states was stopped by its limit of {done.killed}")
        if done.code:
            raise Open("unsupported", f"no reachable states: {done.said.strip()[-300:]}")
        found = json.loads((self.dir / "reach.json").read_text())
        if not found["states"]:
            raise Open("unsupported", "no admitted start is known")
        self.language = Language(json.loads((self.dir / "types.json").read_text()), found["states"][0])
        self.sample = Sample(self.language)
        for v, parent in zip(found["states"], found["parents"], strict=True):
            self.sample.add(v, parent)
        self.starts = sum(p is None for p in found["parents"])
        # Every successor of a start is in the sample only if none was left out for the limit.
        self.first = found["starts"] < self.limit and len(found["states"]) < self.limit or self.expanded()
        self.log.say("sample", states=len(self.sample.states), closed=found["closed"], starts=found["starts"], gap=found["gap"],
                     observations=len(self.language.observations), skipped=self.language.skipped)
        if found["failed"]:
            raise Violation(self.sample.path(found["failed"][0]))

    def expanded(self) -> bool:
        """The search goes breadth first, so a state two steps from a start shows that the starts are done."""
        parents = self.sample.parents
        return any(p is not None and parents[p] is not None for p in parents)

    def text(self, clauses: list[str], name: str = "synth") -> str:
        """An ordinary hint: the clauses as predicates, and a model that asks for them."""
        declared = self.language.invariants
        body = "".join(f"    fn clause_{i}(self) -> Bool {{\n        {c}\n    }}\n" for i, c in enumerate(clauses))
        names = [*declared, *(f"{self.language.owner}::clause_{i}" for i in range(len(clauses)))]
        impl = f"impl {self.language.owner} {{\n{body}}}\n" if clauses else ""
        return f"{impl}\nmodel {name} {{\n    ..{self.name};\n    invariants = [{', '.join(names)}];\n}}\n"

    def hint(self, clauses: list[str]) -> str:
        """The graph of the source with these clauses."""
        self.asked += 1
        name = f"q{self.asked}"
        before = spent_children()
        try:
            self.model.source(name, "\n".join([self.source, self.adds, self.text(clauses)]))
        except RuntimeError as e:
            raise Open("unsupported", f"the clauses are no Spock: {e}") from e
        finally:
            self.budget.children += spent_children() - before
        return f"{name}.json"

    def drop(self, graph: str) -> None:
        """A run asks many questions, and their graphs are no evidence."""
        (self.dir / graph).unlink()
        shutil.rmtree(self.dir / graph.removesuffix(".json"))

    def relative(self, assumed: list[Clause], goals: list[Cube], states: list[Any] = [], first: bool = False) -> list[dict[str, Any]]:
        """For each goal, and then for each state that no step should reach: preserved, lost with a step, or unknown. With
        `first` the goals after one that is preserved are skipped."""
        texts = [c.text for c in assumed] + [self.language.clause(g) for g in goals]
        graph = self.hint(texts)
        (self.dir / "avoid.json").write_text(json.dumps(states))
        done = self.probe("relative", "graph.json", self.name, graph, "synth", "avoid.json" if states else "-",
                          f"assumed={len(self.language.invariants) + len(assumed)}", f"first={int(first)}", *self.options,
                          most=SLOW if self.stopped else QUESTION)
        self.drop(graph)
        lines = [json.loads(x) for x in done.said.splitlines() if x.startswith("{")]
        missing = len(goals) + len(states) - len(lines)
        if done.code and not done.killed:
            raise Open("unsupported", done.said.strip()[-300:])
        for x in lines:
            self.log.say("question", status=x["status"], assumed=len(assumed), why=x.get("why"))
        if done.killed:
            self.log.say("question-stopped", by=done.killed, left=missing)
        return lines + [{"status": "unknown", "why": "timeout" if done.killed else "skipped"}] * missing

    def nearby(self, assumed: list[Clause], goals: list[Cube], *, first: bool = False) -> dict[str, Any]:
        """Find failures of induction next to known states. With no goals, `first` asks for only one frame failure."""
        graph = self.hint([c.text for c in assumed] + [self.language.clause(g) for g in goals])
        (self.dir / "near.json").write_text(json.dumps(self.met * 20 + self.sample.states))
        done = self.probe("nearby", "graph.json", self.name, graph, "synth", "near.json", f"tries={NEARBY}",
                          f"assumed={len(self.language.invariants) + len(assumed)}", f"seed={self.random.randrange(1 << 30)}",
                          f"first={int(first)}", *self.options)
        self.drop(graph)
        lines = [json.loads(x) for x in done.said.splitlines() if x.startswith("{")]
        found = lines[0] if lines else {"tried": 0, "inside": 0, "own": [], "lost": []}
        self.log.say("nearby", tried=found["tried"], inside=found["inside"], own=[x["why"] for x in found["own"]],
                     lost=[x["breaks"] for x in found["lost"]], stopped=done.killed)
        return found

    def alive(self, assumed: list[Clause]) -> dict[str, Any]:
        """Is some state of the frame a deadlock? This is what the writer asks last."""
        graph = self.hint([c.text for c in assumed])
        done = self.probe("alive", "graph.json", self.name, graph, "synth", "-",
                          f"assumed={len(self.language.invariants) + len(assumed)}", *self.options, most=SLOW)
        self.drop(graph)
        lines = [json.loads(x) for x in done.said.splitlines() if x.startswith("{")]
        found = lines[0] if lines else {"status": "unknown", "why": "timeout" if done.killed else done.said.strip()[-200:]}
        self.log.say("alive", status=found["status"], why=found.get("why"))
        return found

    # Frames

    def at(self, level: int) -> list[Clause]:
        """The clauses of a frame. A clause of a later frame holds in every earlier one."""
        return [c for c in self.clauses if c.level >= level and c.dead is None]

    def learn(self, state: Any, parent: int | None) -> int:
        """A state that a run reaches, with some that follow it. Every clause that is false of one of them dies."""
        new = frozen(state) not in self.sample.known
        at = self.sample.add(state, parent)
        self.refuse(state, at)
        if new:
            self.explore(at)
        return at

    def explore(self, at: int) -> None:
        """The states around one that the sample did not have, since those of the sample are not like it."""
        (self.dir / "from.json").write_text(json.dumps([self.sample.states[at]]))
        done = self.probe("further", "graph.json", self.name, "from.json", "further.json", FURTHER)
        if done.code:
            return
        found = json.loads((self.dir / "further.json").read_text())
        places = [at]
        for v, parent in zip(found["states"][1:], found["parents"][1:], strict=True):
            places.append(self.sample.add(v, places[parent]))
            self.refuse(v, places[-1])
        self.log.say("explored", states=len(places), sample=len(self.sample.states))
        if found["failed"]:
            raise Violation(self.sample.path(places[found["failed"][0]]))

    def refuse(self, state: Any, at: int) -> None:
        look = shown(self.language, state)
        for c in self.clauses:
            if c.dead is None and any(matches(x, look) for x in c.instances):
                c.dead = "reachable"
                self.log.say("killed", clause=c.text, state=at, depth=len(self.sample.path(at)))

    def admit(self, cube: Cube, level: int, why: str) -> bool:
        """Put the clause of a cube into the frames up to `level`. No start and no reachable state may be in the cube."""
        text = self.language.clause(cube)
        at = self.sample.hit(cube)
        if at is not None:
            start = self.sample.parents[at] is None
            self.log.say("rejected", clause=text, by="a start" if start else "a reachable state", state=at)
            return False
        for c in self.clauses:
            if c.text == text and c.dead is None:
                c.level = max(c.level, level)
                return True
        if len(self.clauses) >= self.most:
            raise Exhausted(f"{self.most} clauses")
        self.clauses.append(Clause(cube, text, level, self.round, self.language.instances(cube)))
        self.log.say("clause", clause=text, level=level, why=why)
        return True

    # Obligations

    def block(self, state: Any, level: int, depth: int = 0) -> int | None:
        """Show that no run gets to the state within `level` steps. If one does, give its place in the sample.

        A predecessor of the state is an obligation one frame earlier, and so is a state from which a step breaks a clause that
        would exclude it. The second kind may fail: then the clause has to do without."""
        doubted, look = Sample(self.language), shown(self.language, state)
        alone = False  # no step from the frame before gets to the state itself
        self.log.say("obligation", level=level, depth=depth)
        for _ in range(TRIES):
            key = frozen(state)
            if key in self.sample.known:
                return self.sample.known[key]
            if any(matches(x, look) for c in self.at(level) for x in c.instances):
                return None
            offers = self.offers(state, doubted)
            # At level one the starts and their successors suffice. Admit only to this frame.
            # Pushing it further or closing the proof still requires an induction check.
            if level <= 1 and self.first:
                if any(self.admit(cube, 1, "one step from the starts") for cube in offers):
                    return None
                raise Open("language", "no clause tells the state from the reachable ones")
            # Otherwise first try a clause that every step from the last frame keeps.
            if self.pick(offers, self.at(self.frame), self.frame + 1, "inductive") is None:
                return None
            if key in self.sample.known:
                continue
            if level <= 1:
                raise Open("no-witness", "not every successor of a start is known")
            if depth >= DEEP:
                raise Open("no-witness", f"{DEEP} obligations wait for each other, so nobody knows whether the state is reachable")
            if not alone:
                answer = self.relative(self.at(level - 1), [], [state])[0]
                if answer["status"] == "unknown":
                    raise Open("timeout" if answer["why"] == "timeout" else "no-witness",
                               f"no predecessor is known, and none is excluded: {answer['why']}")
                if answer["status"] == "lost":
                    at = self.block(answer["state"], level - 1, depth + 1)
                    if at is not None:
                        return self.learn(state, at)
                    continue
                alone = True
            answer = self.pick(offers, self.at(level - 1), level, "relative")
            if answer is None:
                return None
            if "state" not in answer:
                break
            try:
                at = self.block(answer["state"], level - 1, depth + 1)
            except Open as e:
                self.log.say("doubted", kind=e.kind, detail=e.detail)
                doubted.add(answer["successor"], None)
            else:
                if at is not None:
                    self.learn(answer["successor"], at)
        raise Open("language", "no clause was found that excludes the state and that steps keep")

    def pick(self, offers: list[Cube], frame: list[Clause], level: int, why: str) -> dict[str, Any] | None:
        """Take the first of these whose clause every step from the frame keeps. If there is none, give the answer for the first."""
        some, near = offers[:OFFERS], []
        if self.stopped and some:
            # Questions are dear here, so a cheap search takes out what it can first.
            found = self.nearby(frame, offers)["lost"]
            first = len(self.language.invariants) + len(frame)
            near = [{"status": "lost", **x} for x in found]
            some = [c for i, c in enumerate(offers) if all(x["breaks"] != first + i for x in found)][:2]
        if not some:
            for x in near:
                if frozen(x["state"]) in self.sample.known:
                    self.learn(x["successor"], self.sample.known[frozen(x["state"])])
            return near[0] if near else {"status": "unknown"}
        answers = self.relative(frame, some, first=True)
        for cube, answer in zip(some, answers, strict=True):
            if answer["status"] == "preserved" and self.admit(cube, level, why):
                return None
        lost = [a for a in answers if a["status"] == "lost"] + near
        # A step from a reachable state is one more reachable state.
        for answer in lost:
            if frozen(answer["state"]) in self.sample.known:
                self.learn(answer["successor"], self.sample.known[frozen(answer["state"])])
        return lost[0] if lost else {"status": "unknown"}

    # Generalization

    def whole(self, state: Any) -> tuple[Literal, ...]:
        """Everything that the state shows."""
        out = []
        for o, v in zip(self.language.observations, self.language.look(state), strict=True):
            finite = self.language.values(o.type) is not None
            out.append(Literal(o, frozenset([v]) if finite else (v, v)))
        return tuple(out)

    def cost(self, cube: Cube) -> float:
        """Small for a cube with many states, whose clause says much."""
        total = 0.0
        for x in cube.literals:
            every = self.language.values(x.seen.type)
            total += 1 + (math.log2(len(every) / len(x.allowed)) if every else 2.0)
        return total + 0.25 * len(self.language.elements(cube))

    def smaller(self, whole: tuple[Literal, ...], order: list[int], ordered: bool, shades: Shades) -> Cube:
        """Drop literals, then allow more values, as long as no reachable state gets in."""
        kept = dict(enumerate(whole))
        for i in order:
            x = kept.pop(i)
            if not kept or not shades.free(kept, ordered):
                kept[i] = x
        kept = dict(sorted(kept.items()))
        for i in kept:
            self.widen(kept, i, ordered, shades)
        return Cube(tuple(kept.values()), ordered)

    def widen(self, kept: dict[int, Literal], i: int, ordered: bool, shades: Shades) -> None:
        """Let the literal allow every value more that lets no reachable state in."""
        seen, allowed = kept[i].seen, kept[i].allowed
        every = self.language.values(seen.type)
        more: list[Any] = []
        if every is None:
            more = [(allowed[0], None), (None, allowed[1])]
        elif seen.type[0] != BOOL and not any(self.language.inside(v, seen.type) for v in every):
            more = [v for v in every if v not in allowed]
        for v in more:
            wide = v if every is None else kept[i].allowed | {v}
            if every is not None and len(wide) == len(every):
                return
            old, kept[i] = kept[i], Literal(seen, wide)
            if not shades.free(kept, ordered):
                kept[i] = old
            elif every is None:
                return

    def offers(self, state: Any, doubted: Sample) -> list[Cube]:
        """Cubes of the state without a reachable or a doubted one, the most general first."""
        whole = self.whole(state)
        shades = Shades(self.language, whole, [self.sample, doubted])
        found: dict[str, Cube] = {}
        for ordered in (False, True) if any(t[0] == RANGE for t in self.language.indices) else (False,):
            if not shades.free(dict(enumerate(whole)), ordered):
                continue  # the state with its elements renamed is reachable
            for _ in range(ORDERS):
                order = list(range(len(whole)))
                self.random.shuffle(order)
                small = self.smaller(whole, order, ordered, shades)
                try:
                    found.setdefault(self.language.clause(small), small)
                except Unsupported:
                    continue
                self.budget.check()
        ranked = sorted(found.values(), key=lambda c: (self.cost(c), self.language.clause(c)))
        self.log.say("offers", cubes=len(ranked), first=self.language.clause(ranked[0]) if ranked else None)
        return ranked

    # Rounds

    def ask_writer(self, clauses: list[Clause], name: str) -> Failure | None:
        """Give the clauses to the unchanged writer. Nothing means that it made a certificate."""
        graph = self.hint([c.text for c in clauses])
        for old in (self.dir / name, self.dir / f"{name}.failure"):
            old.unlink(missing_ok=True)
        done = self.budget.run([self.paths["writer"], "graph.json", self.name, graph, "synth", name, *self.options], self.dir, WRITER)
        self.drop(graph)
        if done.code == 0:
            self.log.say("certificate", clauses=len(clauses), cpu=round(done.cpu, 2), kb=(self.dir / name).stat().st_size // 1000)
            return None
        if done.killed:
            self.budget.check()
            self.stopped = True
            self.log.say("writer-stopped", round=self.round, by=done.killed, clauses=len(clauses))
            raise Open("timeout", f"the writer was stopped at {done.cpu:.0f} CPU s ({done.killed}), before it closed or lost a branch")
        found = failure(self.dir / f"{name}.failure")
        if found is None:
            raise Open("unsupported", done.said.strip()[-300:])
        (self.dir / f"round{self.round}.failure.json").write_bytes((self.dir / f"{name}.failure").read_bytes())
        return found

    def settle(self, found: Failure, clauses: list[Clause]) -> None:
        """Act on one failure of the writer."""
        declared = len(self.language.invariants)
        lost = found.breaks if found.breaks is not None else found.lost
        mine = clauses[lost - declared] if lost is not None and lost >= declared else None
        self.log.say("failure", round=self.round, phase=found.phase, kind=found.kind, obligation=found.obligation[:200],
                     branch=found.branch, lost=mine.text if mine else lost, why=found.why, cells=found.cells,
                     state=found.state, successor=found.successor)
        if found.kind == "start":
            if mine is None:
                raise Open("start", f"the starts are not covered: {found.obligation[:200]}")
            mine.dead = "a start"
            self.log.say("killed", clause=mine.text, by="a start")
            return
        if found.kind != "cti":
            raise Open(found.kind, f"{found.phase}: {found.obligation[:200]}")
        self.met.append(found.state)
        at = self.block(found.state, self.frame)
        if at is None:
            return
        # The state is reachable, so the step from it is a step of a run.
        if found.successor is None:
            raise Violation(self.sample.path(at))
        if found.breaks is None:
            # A constraint leaves the successor out, or has no result on it. Neither verdict stands then.
            raise Open("excluded", f"at a reachable state: {found.why}")
        after = self.learn(found.successor, at)
        if mine is None:
            raise Violation(self.sample.path(after))
        if mine.dead is None:
            raise ValueError("a reachable state does not break the clause that it is said to break")

    def push(self) -> None:
        """Move each clause of the last frame on that every step from the frame keeps. The others stay behind."""
        here = [c for c in self.at(self.frame) if c.level == self.frame]
        if here:
            for c, answer in zip(here, self.relative(self.at(self.frame), [c.cube for c in here]), strict=True):
                if answer["status"] == "preserved":
                    c.level += 1
                self.log.say("push", clause=c.text, status=answer["status"], level=c.level)
        self.frame += 1

    def discover(self) -> list[Clause]:
        """Clauses with which the writer makes a certificate."""
        self.load()
        for self.round in range(1, self.rounds + 1):
            self.budget.check()
            clauses = self.at(self.frame)
            found = self.elsewhere(clauses) if self.stopped else self.failure_of(clauses)
            if found is None:
                return clauses if self.stopped else self.fewer(clauses)
            self.settle(found, clauses)
            if self.round > 1:
                self.push()
        raise Exhausted(f"{self.rounds} rounds")

    def failure_of(self, clauses: list[Clause]) -> Failure | None:
        """What the writer says, or if it is stopped what the other searches say."""
        try:
            return self.ask_writer(clauses, "discovery.json")
        except Open as e:
            if e.kind != "timeout":
                raise
        return self.elsewhere(clauses)

    def elsewhere(self, clauses: list[Clause]) -> Failure | None:
        """A failure of induction that the writer did not get to. Nothing means that none was found, and the clauses go to the
        final proof without a certificate. That is no claim that they are inductive."""
        found = self.nearby(clauses, [])["own"]
        # A failure of the model itself says more than one of a clause.
        declared = len(self.language.invariants)
        found.sort(key=lambda x: (x["breaks"] is not None, x["breaks"] is not None and x["breaks"] >= declared))
        if found:
            x = found[0]
            return Failure("nearby", x["why"], None, [], {}, x["state"], x["successor"], x["why"], x["breaks"])
        stuck = self.alive(clauses)
        if stuck["status"] == "lost":
            return Failure("alive", "deadlock", None, [], {}, stuck["state"], None, "the state is a deadlock", None)
        self.log.say("unclosed", clauses=[c.text for c in clauses], alive=stuck["status"])
        return None

    def fewer(self, clauses: list[Clause]) -> list[Clause]:
        """Leave out what the certificate does not need, the most special first. This is optional work, so it stops at half
        of what is left."""
        until = self.budget.cpu + self.budget.left / 2
        for c in sorted(clauses, key=lambda c: -self.cost(c.cube)):
            if self.budget.cpu > until:
                break
            rest = [x for x in clauses if x is not c]
            try:
                if self.ask_writer(rest, "smaller.json") is None:
                    clauses = rest
            except Open:
                pass
        self.log.say("proposal", clauses=[c.text for c in clauses])
        return clauses


def spent_children() -> float:
    return Watch.ended()


def write_hint(synth: Synth, clauses: list[Clause]) -> Path:
    """The proposal as a file like those of `../hints/`, with what it was made from."""
    path = synth.dir / "synth.spock"
    head = (f"// Proposed by v11_sym/synthesis, and no evidence by itself. Clauses: {len(clauses)}. Seed: {synth.seed}.\n"
            f"// model {prove['named'](synth.row)}\n// graph {synth.digest}\n// generator {DIGEST}\n")
    path.write_text(head + synth.text([c.text for c in clauses]))
    return path


def meta(path: Path) -> dict[str, str]:
    return dict(x.removeprefix("// ").split(" ", 1) for x in path.read_text().splitlines()[1:4])


def model_class() -> type:
    """`Model` of `../prove.py`, unchanged but for the graph that a proposal belongs to and a hook between writer and kernel."""
    base = prove["Model"]

    class Final(base):  # type: ignore[misc, valid-type]
        graph_digest: str | None = None
        spoil = staticmethod(lambda cert: None)

        def hint(self) -> None:
            super().hint()
            found = hashlib.sha256((self.dir / "graph.json").read_bytes()).hexdigest()
            if self.graph_digest is not None and found != self.graph_digest:
                raise ValueError(f"stale graph: the proposal is for {self.graph_digest[:12]} and the source has {found[:12]}")
            self.spoil(self.dir / "cert.json")

    return Final


def final(row: dict[str, str], hint: Path, paths: dict[str, Path], out: Path, cpu: float = REPLAY_CPU,
          spoil: Any = None) -> dict[str, object]:
    """Prove and audit the row with the proposal as its hint, by the unchanged `../prove.py`, one process at a time."""
    out.mkdir(parents=True)
    scope = prove["Model"].theorems.__globals__
    # Neither touches what is checked. `Watch` holds the CPU time, and on a busy machine a limit in wall time says nothing.
    scope["JOBS"], scope["SECONDS"] = 1, 36000
    model = model_class()({**row, "hint": f"{hint}::synth"}, {**paths, "out": out})
    model.graph_digest = meta(hint)["graph"]
    if spoil:
        model.spoil = spoil
    with Watch(cpu) as watch:
        record = model.attempt()
    if watch.killed and record["outcome"] == "safe":
        raise ValueError("a proof passed although a process of it was killed")
    if watch.killed:
        record["detail"] = f"budget: {watch.killed} ({record['detail']})"
    log = model.dir / "ProofAudit.log"
    record["audit"] = " | ".join(x for x in log.read_text().splitlines() if x.strip()) if log.exists() else "-"
    if record["outcome"] == "safe":
        lines = log.read_text().splitlines()
        for want in AUDIT:
            if want not in lines:
                record.update(outcome="open", detail=f"the audit does not say {want!r}")
    return record


RECEIPT = ("model", "outcome", "kind", "scope", "seed", "rounds", "candidates", "rejected", "killed", "clauses", "discovery_cpu_s",
           "discovery_peak_mb", "replay_cpu_s", "replay_peak_mb", "predicates", "parts", "cert_kb", "graph", "generator", "detail")


def receipts(path: Path) -> dict[str, dict[str, str]]:
    if not path.exists():
        return {}
    with path.open() as f:
        return {r["model"]: r for r in csv.DictReader(f, delimiter="\t")}


def keep(path: Path, receipt: dict[str, object]) -> bool:
    """Record a receipt. One of a proof stays when a later attempt does not end in a proof."""
    old = receipts(path)
    name = str(receipt["model"])
    if name in old and old[name]["outcome"] == "safe" and receipt["outcome"] != "safe":
        return False
    old[name] = {k: str(receipt.get(k, "-")) for k in RECEIPT}
    new = path.with_suffix(".new")
    with new.open("w") as f:
        writer = csv.DictWriter(f, RECEIPT, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(old[k] for k in sorted(old))
    os.replace(new, path)
    return True


def attempt(row: dict[str, str], paths: dict[str, Path], seed: int = 1, prove_it: bool = True, **limits: Any) -> dict[str, object]:
    """One model from its source to a receipt. There are three outcomes: `safe` with a proof and its audit, `violation` with a run that
    was replayed, and `open` with the reason."""
    _discovering.on = True
    try:
        synth = Synth(row, paths, seed, **limits)
        receipt, hint = propose(synth)
    finally:
        _discovering.on = False
    if hint is not None and prove_it:
        record = final(row, hint, paths, paths["out"] / f"{synth.dir.name}_final")
        receipt.update(outcome=record["outcome"], replay_cpu_s=record["cpu_s"], replay_peak_mb=record["peak_mb"],
                       **{k: record.get(k, "-") for k in ("predicates", "parts", "cert_kb")})
        if record["outcome"] != "safe":
            receipt.update(kind="replay", detail=record["detail"])
        else:
            receipt["detail"] = record["audit"]
    synth.log.say("end", **receipt)
    return receipt


def propose(synth: Synth) -> tuple[dict[str, object], Path | None]:
    """Discovery, and the proposal if there is one."""
    row, seed = synth.row, synth.seed
    receipt: dict[str, object] = dict(model=prove["named"](row), scope=synth.model.record["scope"], seed=seed, kind="-",
                                      graph=synth.digest[:16], generator=DIGEST[:16], detail="-")
    hint = None
    try:
        clauses = synth.discover()
        hint = write_hint(synth, clauses)
        receipt.update(outcome="proposed", clauses=len(clauses))
    except Open as e:
        receipt.update(outcome="open", kind=e.kind, detail=e.detail)
    except Unsupported as e:
        receipt.update(outcome="open", kind="language", detail=str(e))
    except Exhausted as e:
        receipt.update(outcome="open", kind="budget", detail=f"discovery stopped at its limit of {e}")
    except Violation as e:
        receipt.update(refute(synth, e.trace))
    counts = synth.log.counts
    receipt.update(rounds=synth.round, candidates=len(synth.clauses), rejected=counts.get("rejected", 0),
                   killed=counts.get("killed", 0), discovery_cpu_s=f"{synth.budget.cpu:.1f}",
                   discovery_peak_mb=f"{synth.budget.peak:.0f}")
    if hint is None and synth.clauses:
        write_hint(synth, synth.at(synth.frame))  # what was found, for a reader
    return receipt, hint


def refute(synth: Synth, trace: list[Any]) -> dict[str, object]:
    """Replay a run from its start, first by the evaluator and then in the kernel, as a claim about the source."""
    (synth.dir / "trace.json").write_text(json.dumps(trace))
    done = synth.probe("replay", "graph.json", synth.name, "trace.json", "violation.json")
    if not done.said.startswith("violation"):
        return dict(outcome="open", kind="no-witness", detail=f"the run does not replay: {done.said.strip()[:200]}")
    synth.model.module("Refuted", refutation(synth))
    return dict(outcome="violation", detail=" ".join(done.said.split()))


def refutation(synth: Synth) -> str:
    scope = prove["v11"]["coverage"](synth.model.scope())
    return f"""import V11Cert
import SourceStatementV11
import CanonicalQuote
{prove["HEADER"].replace(" F0.V11.Sym F0.V11.Loads", "")}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{synth.name}"
def scope : F0.Canonical.Coverage := {scope}
def context : Context := ⟨program% "graph.json" "{synth.name}", filters% "graph.json" "{synth.name}"⟩
theorem bound : BoundC graph model scope context := ⟨kernel_rfl%, kernel_rfl%⟩
def trace : List V := trace% "violation.json"
def failure : SourceSem.Failure := failure% "violation.json"

/-- The run is one from an admitted start, and its last state fails as stated. -/
theorem refuted : ViolationC graph model scope trace failure := violationC bound kernel_rfl%
#print axioms refuted
"""


def rows() -> dict[str, dict[str, str]]:
    table = prove["v11"]["table"]
    return {prove["named"](r): r for r in table(SYM / "targets.tsv") + table(SYM / "open.tsv")}


def setting(argv: list[str]) -> dict[str, Path]:
    names = ("build", "out", "lean", "dump", "native")
    paths = {k: Path(x).resolve() for k, x in zip(names, argv, strict=True)}
    paths["writer"] = paths["native"] / "symhint"
    return paths


def main() -> None:
    paths = setting(sys.argv[1:6])
    words = sys.argv[6:]
    seed = next((int(x[5:]) for x in words if x.startswith("seed=")), 1)
    known, failed = rows(), False
    wanted = [x for x in words if not x.startswith("seed=")]
    if missing := [x for x in wanted if x not in known]:
        raise SystemExit(f"not in targets.tsv or open.tsv: {missing}")
    paths["out"].mkdir(parents=True, exist_ok=True)
    for name in wanted:
        begin = time.monotonic()
        receipt = attempt(known[name], paths, seed)
        kept = keep(paths["out"] / "receipts.tsv", receipt)
        print(*(f"{k}={receipt.get(k, '-')}" for k in RECEIPT), f"wall={time.monotonic() - begin:.0f}s",
              "" if kept else "(an earlier proof stays)", flush=True)
        failed |= receipt["outcome"] != "safe"
    raise SystemExit(failed)


if __name__ == "__main__":
    main()

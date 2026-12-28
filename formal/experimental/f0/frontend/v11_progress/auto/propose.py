"""Find the ranks of a request from its source alone, and prove its progress properties with them.

    python3 -B propose.py BUILD OUT LEAN DUMP WRITER [PATH.spock::MODEL ...]

The arguments are those of ../check.py, and PATH is from the root of the repository. Without a name, every request runs that
../requests.tsv says `check.py` can take. That table only says what to run. From the graph on, a proposal depends on the graph
and the name of the model, and on the numbers of policy.py.

1. **Read.** `progresshint request` says what the source asks: its fairness, the parts of its properties, and where its steps are.
2. **Safety.** The certificate for the declared invariants, as they are. If there is none and `proposed.py` runs this, the invariants
   and the split of the state come from the proposer of ../../v11_sym/auto. Otherwise nothing is added to them.
3. **Measures.** For each part that something comes true later, the first of these guesses that the writer can close. The
   search tries the goal at entry, then the zero rank with every region and clause, then intermittent
   strong clauses, then each rank from `terms.ranks` with the surviving region and clause pairs.
4. **Prove.** The kernel checks the `Full` claim, and the audits decide, as in ../check.py.

Nothing here is trusted, and no state is listed or sampled. `won` means that a proof of the whole claim passed. `open` says nothing
about the model: `blame` is the first of these that no guess came past.

| Blame | What was not found |
|---|---|
| `reader` | a reading of the source: a form, a type or a setting that this route does not have |
| `safety` | a proof that the declared invariants are kept, or that they make each predicate and fair action run through |
| `enabledness` | a clause whose action changes every state that is not at the goal. The rank zero decides this |
| `descent` | a rank that no step raises and the clause lowers |
| `replay` | a proof within the limits, from certificates that were found |
| `writer` | an answer of the writer. This is a fault of this route and says nothing about the guesses |
"""
import csv
import json
import re
import runpy
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "v11_sym/synthesis")]
from limits import Budget, Done, Exhausted, Watch  # noqa: E402
from policy import DIGEST, POLICY, Policy  # noqa: E402
from proposer import Proposer  # noqa: E402
from syntax import Node, Syntax, inside, kind  # noqa: E402
from terms import ranks  # noqa: E402

check = runpy.run_path(str(HERE.parent / "check.py"))
prove, Progress = check["prove"], check["Progress"]
FIELDS = ("entry", "model", "outcome", "blame", "invariant", "region", "rank", "helper", "guesses", "hint_cpu_s", "search_cpu_s", "proof_cpu_s",
          "peak_mb", "policy", "detail")
MORE = (*FIELDS, "proposer", "origins", "propose_cpu_s")  # of a run that may ask the proposer
PLACE = re.compile(r"(entry|rest|near|fall|duty|guard|stay|goal|ready|open|finish)(\d+)x(\d+)")


class Open(RuntimeError):
    """No proof was found."""

    def __init__(self, blame: str, detail: str) -> None:
        super().__init__(f"{blame}: {detail}")
        self.blame, self.detail = blame, " ".join(detail.split())[-400:]


@dataclass(frozen=True)
class Request:
    """All that a proposal may depend on."""
    graph: bytes
    model: str


@dataclass(frozen=True)
class Guess:
    rank: Node | None  # none is the rank zero
    helper: int | None  # none asks for the goal at entry
    premise: bool = False
    opener: int | None = None  # when present, prove a recurring opportunity instead of a rank


class Auto(Progress):
    """A request in the place of a row of ../targets.tsv. `name` is only the name of a directory."""

    def __init__(self, request: Request, name: str, paths: dict[str, Path], policy: Policy = POLICY,
                 proposer: Proposer | None = None) -> None:
        super().__init__(dict(entry=f"{name}.spock", adds="-", model=request.model, exclusions="-", constraints="-", states="-", hint="-",
                              options=" ".join(policy.options()), each=str(policy.each), proposal="-", functions="-"), paths)
        self.request, self.policy, self.proposer = request, policy, proposer
        self.base, self.base_model = request.graph, request.model  # what the ranks are added to
        self.tried: Counter[str] = Counter()
        self.guesses = 0
        self.measures_first = False
        self.asks: dict[str, Any] = {}
        self.later: list[dict[str, Any]] = []
        self.record.update(entry=name, invariant="-", region="-", rank="-", helper="-", blame="-", policy=DIGEST[:16])

    # One program at a time, within the limits

    def ask(self, budget: Budget, program: str, *args: object, most: float) -> Done:
        done = budget.run([self.paths[program], *args], self.dir, most)
        self.tally(program, done.cpu, done.peak)
        return done

    def failure(self, name: str) -> str | None:
        """Where a writer stopped, if it says so."""
        path = self.dir / name
        if not path.exists():
            return None
        found = json.loads(path.read_text())
        path.unlink()
        return f"{found['phase']}: {found['obligation']}"

    def hint(self) -> None:
        asks = self.read()
        self.record["invariant"] = "missing"
        self.later = [d for d in asks["asked"]["duties"] if d["later"]]
        try:
            self.safe()
            self.record["invariant"] = "declared"
        except Open as e:
            if self.proposer is None or e.blame != "safety":
                raise
            self.strengthen(self.proposer)
            self.safe()
            self.record["invariant"] = "guessed"
        self.search()
        self.adopt()

    def safe(self) -> None:
        """The certificate that the invariants of `base` are kept."""
        self.source([None] * len(self.later))
        budget = Budget(self.policy.safety, self.policy.memory)
        done = self.ask(budget, "writer", "graph.json", self.request.model, "hint.json", self.base_model, "cert.json",
                        *self.row["options"].split(), most=self.policy.safety)
        self.record["hint_cpu_s"] = f"{budget.cpu:.1f}"
        if done.code:
            said = self.failure("cert.json.failure") or done.said.strip()[-300:]
            raise Open("reader" if "no skeleton" in said else "safety", f"stopped by {done.killed}" if done.killed else said)

    def strengthen(self, proposer: Proposer) -> None:
        """Take the invariants of the proposer and its split of the state. It has to cover the step properties, as the claim does."""
        try:
            answer = proposer.ask(self.request.graph, self.request.model, self.dir / "proposer")
        except (RuntimeError, subprocess.SubprocessError) as e:
            raise Open("writer", str(e)) from e
        said = answer.receipt
        self.record.update(proposer=said["policy"], origins=said.get("origins", "-"), propose_cpu_s=said.get("discovery_cpu_s", "-"))
        if answer.proposal is None:
            raise Open("safety", f"the proposer: {said['outcome']}, {said['kind']}, {said['detail']}")
        options = answer.proposal["options"]
        if self.asks["steps"] is not None and f"edges={self.asks['steps']}" not in options:
            raise Open("safety", "the proposer leaves out the step properties")
        self.row["options"] = " ".join(options)
        self.base, self.base_model = json.dumps(answer.proposal["hint_graph"]).encode(), answer.proposal["hint"]

    def describe(self) -> dict[str, Any]:
        """Read this request once, before choosing the proof to try."""
        (self.dir / "graph.json").write_bytes(self.request.graph)
        if self.asks:
            return self.asks
        done = self.ask(Budget(self.policy.guess, self.policy.memory), "progress_writer", "request", "graph.json", self.request.model,
                        "request.json", most=self.policy.guess)
        if done.code:
            raise Open("reader", f"stopped by {done.killed}" if done.killed else done.said.strip()[-300:])
        self.asks = json.loads((self.dir / "request.json").read_text())
        return self.asks

    def read(self) -> dict[str, Any]:
        found = self.describe()
        if isinstance(found["steps"], str):
            raise Open("reader", f"the step properties are not judged: {found['steps']}")
        for key, what in (("refines", "refinements"), ("constraints", "constraints")):
            if found[key]:
                raise Open("reader", f"no route for {what}")
        if found["asked"] is None:
            raise Open("reader", found.get("readerNote", "a property or the fairness is not judged"))
        for duty in found["asked"]["duties"]:
            if duty["later"] is None:
                raise Open("reader", duty.get("readerNote", "a part of a property has no rule"))
        if found["steps"] is not None:
            # The claim covers every one of them, or it is not Full.
            self.row["options"] += f" edges={found['steps']}"
        self.row["exclusions"] = ",".join(f"{k}@{i}" for k, i in found["omitted"] if k != "step_properties") or "-"
        return found

    # Guesses

    def source(self, ranks_: list[Node | None]) -> list[str]:
        """The base graph with one more function for each measure, and their names. There are always as many, because the
        places of the predicates in both certificates count every function. Nothing that was in the graph changes."""
        s, graph = Syntax(), json.loads(self.base)
        used = {e["text"] for e in inside(graph) if isinstance(e.get("text"), str)}
        free = (n for i in range(len(used) + len(ranks_)) if (n := f"rank_{i}") not in used)
        named = [(next(free), r) for r in ranks_]
        if named:
            entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
            entry["ast"]["items"].append(s.impl(self.asks["owner"], [s.method(n, r or s.integer(0)) for n, r in named]))
        (self.dir / "hint.json").write_text(json.dumps(graph, separators=(",", ":")))
        return [f"{self.asks['owner']}::{n}" for n, _ in named]

    def proposal(self, measures: list[tuple[dict[str, Any], Guess]]) -> None:
        names = self.source([g.rank for _, g in measures] + [None] * (len(self.later) - len(measures)))
        entries = [dict(property=d["property"], part=d["part"], rank=0 if g.rank is None else name,
                        helper=g.helper or 0, immediate=g.helper is None, usePremise=g.premise)
                   for (d, g), name in zip(measures, names) if g.opener is None]
        windows = [[d["property"], d["part"], g.helper, g.opener] for d, g in measures if g.opener is not None]
        proposal = dict(measures=entries, windows=windows, measuresFirst=self.measures_first)
        (self.dir / "proposal.json").write_text(json.dumps(proposal) + "\n")

    def attempt(self, budget: Budget, measures: list[tuple[dict[str, Any], Guess]]) -> str | None:
        """What the writer cannot close with these measures, or nothing if it wrote every certificate."""
        self.proposal(measures)
        (self.dir / "progress.json.failure").unlink(missing_ok=True)  # a writer that was killed may have left one
        done = self.ask(budget, "progress_writer", "graph.json", self.request.model, "hint.json", self.base_model, "cert.json",
                        "proposal.json", "progress.json", *self.row["options"].split(), most=self.policy.guess)
        if not done.code:
            return None
        if done.killed:
            return f"limit: {done.killed}"
        said = self.failure("progress.json.failure") or done.said.strip().removeprefix("uncaught exception: ")[-300:]
        # A duty failure means we got past the fairness checks. On retries,
        # try the new measures first. No certificates carry over between guesses.
        if PLACE.match(said):
            self.measures_first = True
        return said

    def search(self) -> None:
        """One duty after the other. The writer goes through them in order, so it names a later one if this one is closed."""
        asks, later = self.asks, self.later
        budget = Budget(self.policy.search, self.policy.memory)
        clauses = range(len(asks["asked"]["clauses"]))
        guessed = [None, *ranks(json.loads(self.request.graph), asks["owner"], asks["next"], self.policy.terms, self.policy.weights)]
        done: list[tuple[dict[str, Any], Guess]] = []
        try:
            if not later and (said := self.attempt(budget, [])) is not None:
                raise Open("safety" if said else "writer", said or "the writer failed and said nothing")
            for d in later:
                done.append((d, self.first(budget, d, done, guessed, clauses)))
            ranked = [g for _, g in done if g.helper is not None and g.opener is None]
            windows = any(g.opener is not None for _, g in done)
            if ranked:
                self.record.update(region="premise" if any(g.premise for g in ranked) else "guessed", rank="guessed",
                                   helper="mixed" if windows else "guessed")
            elif windows:
                self.record.update(region="-", rank="-", helper="window")
            else:
                self.record.update(region="entry", rank="-", helper="-")
        except Exhausted as e:
            detail = f"the search ended at {e}; {self.summary()}"
            if len(done) < len(later):
                detail = self.at_duty(later[len(done)], detail)
            raise Open(self.furthest(), detail) from e
        finally:
            self.record.update(guesses=self.guesses, search_cpu_s=f"{budget.cpu:.1f}")

    def first(self, budget: Budget, d: dict[str, Any], before: list[tuple[dict[str, Any], Guess]], guessed: list[Node | None],
              clauses: range) -> Guess:
        self.tried.clear()
        here = (d["property"], d["part"])
        regions = (False, True) if d["premise"] else (False,)
        helpers = [(premise, k) for premise in regions for k in clauses]
        self.record.update(region="missing", rank="missing", helper="missing")
        for rank in guessed:
            candidates = [Guess(rank, k, premise) for premise, k in helpers]
            if rank is None:
                candidates.insert(0, Guess(None, None))
                candidates += [Guess(None, k, opener=l) for k in clauses if self.asks["asked"]["clauses"][k]
                               for l in clauses if k != l]
            for guess in candidates:
                self.guesses += 1
                said = self.attempt(budget, [*before, (d, guess)])
                at = PLACE.match(said) if said else None
                if said is None or at and (int(at[2]), int(at[3])) > here:
                    self.behind(said)
                    return guess
                # These checks do not depend on the proposed rank or helper.
                if re.match(r"(serve|answer|preserve)\d", said):
                    raise Open("safety", said)
                if at and (int(at[2]), int(at[3])) < here:
                    # That duty was closed with its measure. A part without one never was, and then the invariant is too weak.
                    closed = any((x["property"], x["part"]) == (int(at[2]), int(at[3])) for x, _ in before)
                    raise Open("writer" if closed else "safety", said)
                step = at[1] if at else said.split(":")[0]
                if at is None and step != "limit" and "does not compile" not in said:
                    raise Open("writer", said)
                self.tried[f"{step}: {said.split(': ', 1)[-1]}"] += 1
                if rank is None and guess.helper is not None and guess.opener is None and step == "rest":
                    # A helper can be disabled outside the premise but enabled everywhere inside.
                    helpers.remove((guess.premise, guess.helper))
        if not clauses and self.furthest() != "replay":
            raise Open("enabledness", self.at_duty(d, "the goal was not proved at entry and the model has no fairness"))
        raise Open(self.furthest(), self.at_duty(d, self.summary()))

    def at_duty(self, duty: dict[str, Any], detail: str) -> str:
        """Restore the occurrence lost when the guesses for one duty are grouped by failure."""
        index = duty["property"]
        place = f"properties[{index}] part {duty['part']}"
        try:
            graph = json.loads(self.request.graph)
            entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
            models = {i["Model"]["name"]["text"]: i["Model"] for i in entry["ast"]["items"] if "Model" in i}
            model = self.request.model
            while current := models.pop(model, None):
                setting = next((e["Set"] for e in current["entries"]
                                if "Set" in e and e["Set"]["key"]["text"] == "properties"), None)
                if setting:
                    value = setting["value"]
                    tag, seq = kind(value)
                    items = seq if tag == "Seq" else [value]
                    place += f" at {entry['path']} byte {items[index]['span']['lo']}"
                    break
                if not current["base"]:
                    break
                model = current["base"]["text"]
        except (IndexError, KeyError, StopIteration, TypeError, ValueError):
            pass
        return f"{place}: {detail}"[:400]

    @staticmethod
    def behind(said: str | None) -> None:
        """What stopped the writer behind this duty is another duty that waits for its measure, or a part without one."""
        if said is not None and "the proposal has no measure" not in said:
            raise Open("safety", said)

    def furthest(self) -> str:
        """The step that no guess came past. `near` and `fall` are only looked at for an enabled clause."""
        steps = {x.split(":")[0] for x in self.tried}
        if steps & {"near", "fall", "finish"}:
            return "descent"
        return "enabledness" if "rest" in steps else "replay" if "limit" in steps else "descent"

    def summary(self) -> str:
        return "; ".join(f"{n} × {what}" for what, n in self.tried.most_common(4)) or "no guess was tried"

    def run_it(self) -> dict[str, object]:
        """The whole of it. A request is won only if the audit of the claim with nothing left out passed."""
        try:
            self.hint()
            self.hint = lambda: None  # `prove` asks for it again  # type: ignore[method-assign]
            before = self.cpu
            with Watch(self.policy.proof, self.policy.memory) as watch:
                try:
                    self.prove()
                except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
                    raise Open("replay", f"stopped by {watch.killed}: {e}" if watch.killed else str(e)) from e
            self.record["proof_cpu_s"] = f"{self.cpu - before:.1f}"
            if any(key not in ("properties", "fairness", "step_properties") for key, _ in self.asks["omitted"]):
                raise Open("replay", "the claim leaves something out")
            self.record["outcome"] = "won"
        except Exhausted as e:
            self.record.update(outcome="open", blame="replay", detail=str(e))
        except Open as e:
            self.record.update(outcome="open", blame=e.blame, detail=e.detail)
        self.record["peak_mb"] = f"{self.peak:.0f}"
        return {k: self.record.get(k, "-") for k in (FIELDS if self.proposer is None else MORE)}


def graph_of(entry: str, dump: Path) -> bytes:
    done = subprocess.run([dump, entry], cwd=prove["ROOT"], capture_output=True, timeout=90)
    if done.returncode:
        raise Open("reader", done.stderr.decode()[:300])
    return done.stdout


def eligible() -> list[str]:
    return [f"{r['entry']}::{r['model']}" for r in check["v11"]["table"](HERE.parent / "requests.tsv") if r["standing"] == "ready"]


def measured(asked: str, paths: dict[str, Path], proposer: Proposer | None = None) -> dict[str, object]:
    """One row. A source that cannot be read is an open one, and does not stop the others."""
    entry, _, model = asked.partition("::")
    try:
        run = Auto(Request(graph_of(entry, paths["dump"]), model), Path(entry).stem, paths, proposer=proposer)
    except (Open, ValueError, OSError, subprocess.SubprocessError) as e:
        detail = e.detail if isinstance(e, Open) else f"{type(e).__name__}: {e}"
        return {**dict.fromkeys(FIELDS, "-"), "entry": entry, "model": model, "outcome": "open", "blame": "reader",
                "policy": DIGEST[:16], "detail": " ".join(detail.split())[-400:]}
    return {**run.run_it(), "entry": entry}


def main() -> None:
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], sys.argv[1:6], strict=True)}
    check["library"](paths, check["GOALS"])
    records = []
    with (paths["out"] / "results.tsv").open("w") as f:
        table = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        table.writeheader()
        for asked in sys.argv[6:] or eligible():
            records.append(measured(asked, paths))
            table.writerow(records[-1])
            f.flush()
            print("\t".join(f"{k}={v}" for k, v in records[-1].items()), flush=True)
    print(f"{sum(r['outcome'] == 'won' for r in records)} of {len(records)} won, policy {DIGEST[:16]}")


if __name__ == "__main__":
    main()

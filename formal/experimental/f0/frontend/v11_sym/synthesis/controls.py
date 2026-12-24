"""Controls of the synthesis loop: what must not become a clause, a refutation, a proof or a lost receipt.

    python3 -B controls.py BUILD OUT LEAN DUMP NATIVE [NAME ...]

The controls of the writer itself are `../weak.py` and `../diagnose.py`. `writer` runs both unchanged and reads their failure
reports with the classifier of this lane.
"""
import hashlib
import json
import runpy
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import synth  # noqa: E402
from language import Cube, Literal  # noqa: E402
from synth import Exhausted, Open, Synth, Violation  # noqa: E402

VOUCHER, CHEAP = "voucher_transaction::cancel", "simple::eight"
FINITE = "tcp::two_peers"
COUNT = 0


def need(ok: bool, what: str) -> None:
    global COUNT
    if not ok:
        raise SystemExit(f"FAILED {what}")
    COUNT += 1
    print(f"passed\t{what}", flush=True)


def raised(kind: type[Exception], go: Callable[[], object]) -> Exception | None:
    try:
        go()
    except kind as e:
        return e
    return None


class Bench:
    def __init__(self, paths: dict[str, Path]) -> None:
        self.paths, self.rows, self.n = paths, synth.rows(), 0

    def at(self, name: str) -> dict[str, Path]:
        out = self.paths["out"] / name
        out.mkdir(parents=True)
        return {**self.paths, "out": out}

    def loaded(self, name: str, model: str = VOUCHER, **more: Any) -> Synth:
        s = Synth(self.rows[model], self.at(name), **more)
        s.load()
        return s


def writer(b: Bench) -> None:
    """The controls of the writer pass as they are, and each of their failures has the right kind here."""
    args = [str(b.paths[k]) for k in ("build",)], [str(b.paths[k]) for k in ("lean", "dump", "writer")]
    out = b.at("writer")["out"]
    for name, last in (("weak", "2 weak hints refused"), ("diagnose", "9 diagnoses as expected")):
        done = subprocess.run([sys.executable, "-B", synth.SYM / f"{name}.py", *args[0], out / name, *args[1]],
                              capture_output=True, text=True)
        need(done.returncode == 0 and done.stdout.strip().splitlines()[-1] == last, f"{name}.py, unchanged: {last}")
    kinds = {str(p.relative_to(out / "diagnose")).split("/")[0]: synth.failure(p)
             for p in sorted((out / "diagnose").rglob("*.failure"))}
    need(all(f.kind == "cti" for k, f in kinds.items() if k != "mutant5"),
         f"{len(kinds) - 1} reports with a state are failures of induction")
    need(kinds["mutant5"].kind == "start" and kinds["mutant5"].state is None,
         "a predicate that no start has is no counterexample to induction")


def refutes(b: Bench) -> None:
    """The provider commits before everybody is prepared. Only a run from a start that the kernel replays is a violation."""
    guards = runpy.run_path(str(synth.SYM / "diagnose.py"))["GUARDS"]
    row = b.rows[VOUCHER]
    text = (synth.prove["ROOT"] / row["entry"]).read_text()
    for g in guards:
        need(text.count(g) == 1, "the guard of the commit is there once")
        text = text.replace(g, "")
    # From 30 states every report of the writer has a state. From 100 to 250 the second has none, which ends as `open`.
    for name, states in (("early", synth.STATES), ("early_chain", 30)):
        paths = b.at(name)
        receipt = synth.attempt(row, paths, states=states, text=text)
        need(receipt["outcome"] == "violation" and '["false",1]' in str(receipt["detail"]),
             f"a commit that waits for nobody, from {states} states: {receipt['detail']}")
        log = next(paths["out"].rglob("log.jsonl")).read_text()
        said = next(paths["out"].rglob("Refuted.log")).read_text()
        need(" ".join(said.split()) == "'refuted' depends on axioms: [propext, Classical.choice, Quot.sound]",
             "the kernel replays the run, with the standard axioms only")
        if states < synth.STATES:
            need('"event": "obligation"' in log and '"event": "failure"' in log, "this run was found from a CTI, by its predecessors")
            trace = json.loads(next(paths["out"].rglob("trace.json")).read_text())
            s = Synth(row, b.at("early_cut"), text=text)
            (s.dir / "cut.json").write_text(json.dumps(trace[1:]))
            said = s.probe("replay", "graph.json", s.name, "cut.json", "none.json").said
            need("no run" in said and not (s.dir / "none.json").exists(), "the same run without its start replays nothing")


def silent(b: Bench) -> None:
    """A report without a state teaches nothing, whatever the reason is."""
    s = b.loaded("silent")
    found = s.ask_writer([], "discovery.json")
    need(found is not None and found.kind == "cti", "the declared invariants alone are not inductive")
    report = s.dir / "discovery.json.failure"
    whole = json.loads(report.read_text())
    for obligation, kind in ((whole["obligation"], "no-witness"), ("stuck: guard", "unsupported"), ("a mark has no term", "unsupported")):
        report.write_text(json.dumps({**whole, "cti": None, "obligation": obligation}))
        null = synth.failure(report)
        e = raised(Open, lambda: s.settle(null, []))
        need(null.kind == kind and isinstance(e, Open) and e.kind == kind, f"a null CTI is open as {kind}")
    need(not s.clauses and len(s.sample.states) == synth.STATES, "it made no clause and no reachable state")
    report.write_text(json.dumps({**whole, "refutes_model": True}))
    need(raised(ValueError, lambda: synth.failure(report)) is not None, "a report that claims to refute the model is refused")


def blockers(b: Bench) -> None:
    """A clause that a start breaks, and one that a reachable state breaks."""
    s = b.loaded("blockers")
    start = s.whole(s.sample.states[0])
    one = next(x for x in start if x.seen.path[0][1] == "h_state")
    need(not s.admit(Cube((one,)), 1, "forced") and not s.clauses, "a cube with a start is no clause")
    s.clauses.append(synth.Clause(Cube((one,)), s.language.clause(Cube((one,))), 1, 0, s.language.instances(Cube((one,)))))
    forced = s.clauses[0]
    found = s.ask_writer([forced], "forced.json")
    need(found is not None and found.phase == "start" and found.kind == "start", "forced in, the writer loses it at the starts")
    s.settle(found, [forced])
    need(forced.dead == "a start" and not s.at(1), "the clause is dead and the model stays")
    hint = synth.write_hint(s, [forced])
    record = synth.final(b.rows[VOUCHER], hint, b.paths, s.dir.parent / "final")
    need(record["outcome"] == "open" and record["audit_roots"] == 0, "as a proposal it is open")
    # False, but the sample is too small to know it.
    small = b.loaded("reachable", states=40)
    late = next(v for v in s.sample.states[::-1] if small.sample.known.get(synth.frozen(v)) is None)
    cube = Cube(small.whole(late))
    need(small.admit(cube, 1, "not known to be false"), "a small sample lets a false clause in")
    small.learn(late, 0)
    need(small.clauses[0].dead == "reachable" and small.clauses[0] not in small.at(1), "a run to its cube kills it, and only it")


def stale(b: Bench) -> None:
    """A proposal belongs to one graph."""
    row = b.rows[CHEAP]
    s = Synth(row, b.at("stale"))
    hint = synth.write_hint(s, []) if s.load() is None else None
    other = hint.with_name("other.spock")
    other.write_text(hint.read_text().replace(s.digest, "0" * 64))
    record = synth.final(row, other, b.paths, s.dir.parent / "final")
    need(record["outcome"] == "open" and "stale graph" in str(record["detail"]), f"a stale graph: {record['detail']}")
    need(not list((s.dir.parent / "final").rglob("Data.lean")), "the kernel was not even asked")


def corrupted(b: Bench) -> None:
    """The proposal of a model that needs none, first as it is and then with its certificate changed."""
    row = b.rows[CHEAP]
    s = Synth(row, b.at("corrupted"))
    s.load()
    hint = synth.write_hint(s, [])
    record = synth.final(row, hint, b.paths, s.dir.parent / "whole")
    need(record["outcome"] == "safe" and all(x in record["audit"].split(" | ") for x in synth.AUDIT), f"unchanged: {record['audit']}")

    def spoiled(change: Callable[[dict[str, Any]], None]) -> Callable[[Path], None]:
        def go(path: Path) -> None:
            cert = json.loads(path.read_text())
            before = json.dumps(cert)
            change(cert)
            if json.dumps(cert) == before:
                raise SystemExit("FAILED the certificate is not changed")
            path.write_text(json.dumps(cert))
        return go

    def no_predicates(cert: dict[str, Any]) -> None:
        cert["hint"][4] = []

    def no_groups(cert: dict[str, Any]) -> None:
        cert["step"][3] = cert["step"][3][:-1]

    def other_start(cert: dict[str, Any]) -> None:
        cert["start"][1][1][2][-1][1]["k"] += 1

    for name, change in (("without predicates", no_predicates), ("without a group of steps", no_groups),
                         ("with another start", other_start)):
        record = synth.final(row, hint, b.paths, s.dir.parent / name.split()[-1], spoil=spoiled(change))
        need(record["outcome"] == "open" and record["audit_roots"] == 0 and record["audit"] == "-",
             f"{name} the kernel refuses: {record['detail']!r:.80}")


def exhausted(b: Bench) -> None:
    """Every limit ends in `open`, and a receipt of a proof outlives it."""
    paths = b.at("exhausted")
    path = paths["out"] / "receipts.tsv"
    proof = {k: "-" for k in synth.RECEIPT} | dict(model=VOUCHER, outcome="safe", detail="an earlier proof")
    need(synth.keep(path, proof), "a receipt of a proof is recorded")
    before = path.read_bytes()
    for i, (what, limit) in enumerate((("CPU", dict(cpu=3.0)), ("rounds", dict(rounds=1)), ("clauses", dict(clauses=0)),
                                       ("memory", dict(memory=5.0)))):
        out = paths["out"] / str(i)
        out.mkdir()
        receipt = synth.attempt(b.rows[VOUCHER], {**paths, "out": out}, **limit)
        need(receipt["outcome"] == "open" and receipt["kind"] in ("budget", "timeout"), f"{what}: {receipt['kind']}, {receipt['detail']}")
        need(not synth.keep(path, receipt) and path.read_bytes() == before, f"{what}: the receipt of the proof has the same bytes")
    s = Synth(b.rows[CHEAP], b.at("replay_limit"))
    s.load()
    hint = synth.write_hint(s, [])
    record = synth.final(b.rows[CHEAP], hint, b.paths, s.dir.parent / "final", cpu=2.0)
    need(record["outcome"] == "open" and "budget: cpu" in str(record["detail"]), f"the final proof has a limit too: {str(record['detail'])[:60]}")


def withheld(b: Bench) -> None:
    """Discovery cannot read a template or a hint, and does not depend on the name of one."""
    synth._discovering.on = True
    try:
        for path in ("templates/two_phase_commit.spock", "hints/boulanger.spock"):
            need(raised(PermissionError, (synth.SYM / path).read_text) is not None, f"{path} cannot be opened in discovery")
    finally:
        synth._discovering.on = False
    s = Synth(b.rows[VOUCHER], b.at("withheld"))
    need(s.row["hint"] == "-" and b.rows[VOUCHER]["hint"] != "-", "the row that discovery has names no hint")
    words = ("heard", "decided", "unfinished", "two_phase_commit", "voucher")
    need(not [x for x in words for n in synth.GENERATOR if x in (HERE / n).read_text()], "the generator names no model and no predicate of the template")


def finite(b: Bench) -> None:
    """On models whose reachable states can all be listed, no answer disagrees with the list."""
    b.rows[FINITE] = dict(entry="spock/specs/tcp.spock", adds="-", model="two_peers", exclusions="properties@5,fairness@8",
                          constraints="constraints@6,step_constraints@7", states="1182", hint="-", options="seq=3", each="4")
    # Breadth first goes up to half of the limit, and the lists have to be whole.
    peers, false, _ = listed(b, FINITE, 1182, 4000)
    states = [peers.sample.states[peers.sample.hit(c)] for c in false]
    outside, steps = 0, 0
    for state in states + peers.sample.states[::10]:
        (peers.dir / "one.json").write_text(json.dumps([state]))
        peers.probe("further", "graph.json", peers.name, "one.json", "next.json", 100)
        found = json.loads((peers.dir / "next.json").read_text())["states"]
        steps += len(found)
        outside += sum(synth.frozen(v) not in peers.sample.known for v in found)
    need(steps > 100 and outside == 0, f"tcp::two_peers: {steps} states that follow a listed one within both kinds of constraint are listed")
    model, false, true = listed(b, VOUCHER, 4199, 10000)
    counts = []
    for some in (false, true):
        some = model.random.sample(some, 40)
        answers = [a["status"] for i in range(0, 40, 8) for a in model.relative([], some[i:i + 8])]
        counts.append({k: answers.count(k) for k in ("preserved", "lost", "unknown")})
    need(counts[0]["preserved"] == 0 and counts[0]["lost"] >= 20,
         f"40 clauses that hold at the starts and fail later: {counts[0]}, so none is called inductive")
    need(counts[1]["preserved"] > 0, f"40 clauses that hold of every listed state: {counts[1]}")


def listed(b: Bench, name: str, count: int, limit: int) -> tuple[Synth, list[Cube], list[Cube]]:
    """A model with all of its states, and the small clauses that hold at its starts: those that fail later, and those that hold."""
    s = b.loaded(f"finite_{name.split('::')[1]}", name, states=limit)
    log = [json.loads(x) for x in (s.dir / "log.jsonl").read_text().splitlines()]
    sample = next(x for x in log if x["event"] == "sample")
    need(sample["closed"] and sample["states"] == count, f"{name} has {count} states, as the finite route says")
    starts = synth.Sample(s.language)
    for v, parent in zip(s.sample.states, s.sample.parents, strict=True):
        if parent is None:
            starts.add(v, None)
    clauses = [c for c in small_clauses(s) if starts.hit(c) is None]
    hits = [s.sample.hit(c) is not None for c in clauses]
    return s, [c for c, x in zip(clauses, hits, strict=True) if x], [c for c, x in zip(clauses, hits, strict=True) if not x]


def small_clauses(s: Synth) -> list[Cube]:
    """Every clause against one value or against two values together, of observations with few values."""
    seen = [(o, sorted(m, key=repr)) for o, m in zip(s.language.observations, s.sample.masks, strict=True) if s.language.values(o.type)]
    one = [Literal(o, frozenset([v])) for o, values in seen for v in values]
    return [Cube((x,)) for x in one] + [Cube((x, y)) for i, x in enumerate(one) for y in one[i + 1:] if x.seen != y.seen]


CONTROLS = dict(writer=writer, refutes=refutes, silent=silent, blockers=blockers, stale=stale, corrupted=corrupted,
                exhausted=exhausted, withheld=withheld, finite=finite)


def main() -> None:
    paths = synth.setting(sys.argv[1:6])
    paths["out"].mkdir(parents=True)
    b = Bench(paths)
    for name in sys.argv[6:] or CONTROLS:
        print(f"== {name}", flush=True)
        CONTROLS[name](b)
    print(COUNT, "passed")


if __name__ == "__main__":
    main()

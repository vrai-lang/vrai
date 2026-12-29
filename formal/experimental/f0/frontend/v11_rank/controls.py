"""Controls: rankings that hold are proved, and those that do not have no proof at all.

    python3 -B controls.py BUILD OUT LEAN DUMP WRITER RANKER SPOCK
    python3 -B controls.py --projected BUILD LEAN DUMP

- The projected eventuality proofs run against fresh source graphs, also on their own with --projected.
- The models of controls/ that hold are proved and audited. A search of all their reachable states finds no
  obligation that fails.
- Each broken model, and `ewd998::small_live` broken in one place, must be refused by the writer at the obligation that is
  broken. For a small model the search says which obligations fail, and these must be exactly the expected ones. For
  each of them the kernel follows a path from a start and proves `¬ LiveK`: no certificate and no other proof exists.
- `spock prove` (SPOCK) must certify the first and reject the others for the same obligations. On one of the broken
  targets its solver runs out of time at the obligation, and the table says so.
- The reader refuses what it has no rule for, and the kernel proves `¬ LiveK` there too. One of these is the ranking of
  `small_live` for the fairness of the spec that it refines.
- Beside a proof, a file with another source, table, predicate, claim or certificate must not compile, and the audit
  must refuse a proof that goes around the checks.
"""
import json
import re
import runpy
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
rank = runpy.run_path(str(HERE / "rank.py"))
sym, Ranking = rank["sym"], rank["Ranking"]
HEADER, ROOT = sym["HEADER"], sym["ROOT"]
SMALL = "formal/experimental/f0/frontend/v11_rank/controls/{}.spock"
LEFT = "fairness@2,properties@4,rankings@5"
TARGET = "ewd998::small_live"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# File, model, ranking, constraints, what the claim leaves open.
HOLD = [
    ("countdown", "finishes", 0, "-", "-"),
    ("countdown", "fenced", 0, "constraints@7", "-"),
    ("countdown", "gated", 0, "step_constraints@7", "-"),
    ("countdown", "two", 0, "-", "properties@4,rankings@5"),
    ("countdown", "two", 1, "-", "properties@4,rankings@5"),
    ("halves", "halves", 0, "-", "-"),
]
# Model, constraints, where the writer gives up, every obligation that fails.
BREAK = [
    ("stalled", "-", "node or edge", {"node"}),
    ("losing", "-", "stay", {"stay"}),
    ("refilling", "-", "edge", {"edge"}),
    ("level", "-", "node or edge", {"edge"}),
    ("below", "-", "natural", {"natural"}),
    ("huge", "-", "node or edge", {"natural", "edge"}),
    ("idle", "-", "node or edge", {"edge"}),
    ("excluded", "constraints@7", "agree", {"node", "agree"}),
    ("stranger", "-", "sub_action", {"sub"}),
]
# File, model, ranking, what the reader says.
REFUSED = [
    ("countdown", "wrong_helper", 0, "helper"),
    ("countdown", "strong", 0, "fairness"),
    ("countdown", "levels", 0, "levels"),
    ("countdown", "finishes", 1, "no such ranking"),
    ("ewd998", "small_live", 0, "target"),
]
RANK = "self.round() * N + self.token.pos"
WAKE = """    // A node wakes up without a message. The token has not passed node 0, so Safra's invariant still holds.
    action wake(self, i: Node) -> State {
        require i == 0 && !self.active[i];
        Self { ..self, active: self.active.update(i, true) }
    }

    action next(self)"""
# Label, replacements, where the writer gives up, an obligation that fails, what the engine says.
MUTANTS = [
    ("a node that wakes up after termination", [
        ("    action next(self)", WAKE),
        ("self.recv_msg(i), self.deactivate(i) }", "self.recv_msg(i), self.deactivate(i), self.wake(i) }")],
     "stay", "stay", "failed"),
    ("a token that stops at node 1", [("require i != 0;", "require i > 1;")], "node or edge", "node", "failed"),
    ("a rank without the round", [(RANK, "self.token.pos")], "node or edge", "edge", "failed"),
    ("a rank that overflows", [(RANK, "self.round() * 9223372036854775807 + self.token.pos")],
     "node or edge", "natural", "failed"),
    ("a constraint that excludes the token's progress",
     [("} && self.token.q <= 9\n", "} && self.token.q <= 9 && self.token.pos != 1\n")], "agree", "agree", "failed"),
    ("the environment as the helper", [("weakly_fair(State::system)", "weakly_fair(State::environment)"),
                                      ("(State::rank, State::system)", "(State::rank, State::environment)")],
     "node or edge", "node", "unknown"),
    ("a region that starts before termination", [("leads_to(State::termination,", "leads_to(State::type_ok,")],
     "node or edge", "edge", "failed"),
]
# How the engine names each obligation.
VC = {"natural": "VC 1, rank is natural", "node": "VC 2, node rule", "edge": "VC 3, edge rule",
      "stay": "leads-to, stay", "sub": "is a sub-action of next"}


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def small(file: str, model: str, place: int, constraints: str, left: str) -> dict[str, str]:
    return dict(entry=SMALL.format(file), adds="-", model=model, ranking=str(place), exclusions=LEFT, open=left,
                constraints=constraints, states="-", hint="-", options="-", each="8")


def search(model, limit: int) -> dict:
    """Where each obligation first fails, among at most this many reachable states."""
    paths = model.paths
    model.paths = {**paths, "writer": paths["ranker"]}
    model.run("breach", ["breach", "graph.json", model.row["model"], model.row["ranking"], str(limit), "breach.json"], None)
    model.paths = paths
    return json.loads((model.dir / "breach.json").read_text())


def engine(model, spock: Path, source: Path) -> tuple[str, set[str]]:
    """What the engine says of the ranking, and the obligations that it refutes or, if it says `unknown`, gives up."""
    done = subprocess.run([spock, "prove", model.row["entry"], "--model", model.row["model"], "--json", "--no-cache"],
                          cwd=source, capture_output=True, text=True, timeout=600)
    found = [json.loads(x) for x in done.stdout.splitlines() if '"outcome"' in x]
    need(len(found) == 1 and found[0]["outcome"]["kind"] in ("proved", "failed", "unknown"),
         f"{model.row['model']}: no verdict: {done.stdout[-600:]}")
    said, live = found[0]["outcome"]["kind"], found[0]["liveness"]
    labels = [f["label"] for f in found[0].get("unknowns" if said == "unknown" else "failures", [])]
    kinds = {k for k, text in VC.items() if any(text in label for label in labels)}
    return said, kinds | ({"agree"} if live["agree"] == "no" else set())


def allowed(said: str, names: list[str]) -> None:
    """The kernel's own list of axioms, for each of these theorems."""
    for name in names:
        found = re.search(rf"'{re.escape(name)}' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", said, re.S)
        need(found is not None and {x.strip() for x in (found[1] or "").split(",")} - {""} <= AXIOMS, f"axioms of {name}: {said}")


def projected(build: Path, lean: Path, dump: Path) -> None:
    """Check the hand-written proofs independently of the symbolic writers and the SMT solver."""
    v11 = HERE.parent / "v11"
    sources = {
        "rank": ROOT / "ci/language_pairs/last/rank.spock",
        "two": v11 / "controls/ranking_eventually.spock",
        "countdown": HERE / "controls/countdown.spock",
        "ewd": ROOT / "spock/specs/ewd998.spock",
    }
    with tempfile.TemporaryDirectory() as tmp:
        for name, source in sources.items():
            graph = subprocess.check_output([dump, source.relative_to(ROOT)], cwd=ROOT, timeout=90)
            (Path(tmp) / f"{name}.json").write_bytes(graph)
        env = sym["cache_build"].lean_environment(str(build / "lib"))
        result = subprocess.run([lean, "-j1", "-s65536", "-M8000", "-DwarningAsError=true",
                                 v11 / "V11RankingControls.lean"], cwd=tmp, env=env, timeout=900,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    names = ["named_source", "siblings", "positive", "negative", "substituted", "unreachable", "still_live", "transient"]
    roots = [f"RankingControls.{name}" for name in names] + ["RankingStatementV11.Eventually.of_leads"]
    allowed(result.stdout, roots)
    print(f"V11RankingControls: {len(sources)} graphs, {len(roots)} axiom checks passed", flush=True)


def refute(model, kinds: dict[str, dict]) -> None:
    """The kernel follows the path to each failure."""
    text = []
    for kind, found in kinds.items():
        (model.dir / f"at_{kind}.json").write_text(json.dumps(found))
        read = {k: f'(sym% "at_{kind}.json" "{k}" : {t})'
                for k, t in dict(start="V", path="List V", at="V", to="V", kind="Kind").items()}
        text.append(f"""
theorem {kind}_fails (scope : F0.Canonical.Coverage) : ¬ LiveK graph model {model.row["ranking"]} scope :=
  not_live (s := {read["start"]}) (path := {read["path"]}) (v := {read["at"]}) (w := {read["to"]})
    (kind := {read["kind"]}) loads reads kernel_rfl% kernel_rfl% kernel_rfl%
#print axioms {kind}_fails
""")
    at = f'"graph.json" "{model.row["model"]}"'
    said = model.module("Refuted", f"""import SymRead
import RankSym
import RankRefute
import RankingStatementV11
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model.row["model"]}"
def context : Context := loaded% {at}
def read : Rankings × Ranked := ranked% {at} {model.row["ranking"]}
theorem loads : readC graph model = .ok context := kernel_rfl%
theorem reads : rankedOf graph model {model.row["ranking"]} = .ok (read.1, read.2) := kernel_rfl%
{"".join(text)}""")
    allowed(said, [f"{kind}_fails" for kind in kinds])


def gives_up(model, where: str) -> str:
    """The safety half has a certificate, and the ranking has none."""
    sym["Model"].hint(model)
    try:
        model.ranker()
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{model.row['model']}: the writer gave a certificate")
    said = model.lost()
    need(said is not None and not (model.dir / "rank.json").exists(), f"{model.row['model']}: no reason")
    need(said.split(": ", 1)[1].startswith(where), f"{model.row['model']}: expected {where}, got {said}")
    return said


def place(paths: dict[str, Path], name: str) -> dict[str, Path]:
    out = paths["out"] / name
    out.mkdir()
    return {**paths, "out": out}


def holds(paths: dict[str, Path], case: tuple) -> tuple[str, object]:
    model = Ranking(small(*case), place(paths, f"holds_{case[1]}_{case[2]}"))
    record, name = model.attempt(), f"{case[1]}[{case[2]}]"
    need(record["outcome"] == "ranked" and record["audit_roots"] == 2, f"{name}: {record['detail']}")
    found = search(model, 5000)
    need(found["all"] and not found["kinds"], f"{name}: the search finds {found['kinds']}")
    verdict, kinds = engine(model, paths["spock"], ROOT)
    need(verdict == "proved" and not kinds, f"{name}: the engine says {verdict} of {kinds}")
    return f"proved\t{name}: {record['scope']}, open {record['open']}, {found['states']} states searched", model


def breaks(paths: dict[str, Path], case: tuple) -> str:
    name, constraints, where, kinds = case
    model = Ranking(small("countdown", name, 0, constraints, "-"), place(paths, f"breaks_{name}"))
    said = gives_up(model, where)
    found = search(model, 5000)
    need(found["all"] and found["kinds"].keys() == kinds, f"{name}: the search finds {set(found['kinds'])}")
    verdict, theirs = engine(model, paths["spock"], ROOT)
    need(verdict == "failed" and theirs == kinds, f"{name}: the engine says {verdict} of {theirs}")
    refute(model, found["kinds"])
    return f"no proof\t{name}: {', '.join(sorted(kinds))} over {found['states']} states; writer: {said}"


def mutant(paths: dict[str, Path], row: dict[str, str], i: int) -> str:
    label, changes, where, kind, told = MUTANTS[i]
    model = Ranking(row, place(paths, f"mutant{i}"))
    text = (ROOT / row["entry"]).read_text()
    for old, new in changes:
        need(old in text, f"{label}: the text to replace is not there")
        text = text.replace(old, new)
    hint = (HERE.parent / "v11_sym" / row["hint"].split("::")[0]).read_text()
    # `hint` makes both graphs from the file in the tree, so it gets the changed text here.
    model.graph = lambda name, *adds, more="": model.source(name.removesuffix(".json"), text + (hint if adds else more))
    said = gives_up(model, where)
    found = search(model, 400)["kinds"]
    need(kind in found, f"{label}: the search finds {set(found)}")
    verdict, theirs = engine(model, paths["spock"], model.dir / "graph")
    need(verdict == told and kind in theirs, f"{label}: the engine says {verdict} of {theirs}")
    refute(model, {kind: found[kind]})
    return f"no proof\t{TARGET}, {label}: {kind}; engine: {verdict}, {', '.join(sorted(theirs))}; writer: {said}"


def refused(paths: dict[str, Path], row: dict[str, str], case: tuple) -> str:
    file, name, k, why = case
    row = {**row, "ranking": str(k)} if file == "ewd998" else small(file, name, k, "-", "-")
    model = Ranking(row, place(paths, f"refused_{name}_{k}"))
    model.graph("graph.json")
    said = model.module("Refused", f"""import RankSym
import RankRefute
import RankingStatementV11
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
theorem refused : rankedOf graph "{name}" {k} = .error (.admission "{why}") := kernel_rfl%
theorem no_proof (scope : F0.Canonical.Coverage) : ¬ LiveK graph "{name}" {k} scope := not_live_unread refused
#print axioms no_proof
""")
    allowed(said, ["no_proof"])
    return f"refused\t{Path(row['entry']).stem}::{name}[{k}]: {why}"


def rejected(model, name: str, label: str, text: str, message: str) -> str:
    try:
        model.module(name, text)
    except RuntimeError as e:
        need(message in (model.dir / f"{name}.log").read_text(), f"{label}: expected {message!r}, got {e}")
        return f"rejected\t{label}: {message}"
    raise SystemExit(f"{label}: it compiles")


def wrong(model, second) -> list[str]:
    """Files that must not compile, beside the proofs of `finishes` and `two`."""
    head, mismatch = f"import Proof\n{HEADER}\n", "(kernel) application type mismatch"
    claims = "theorem bad : RankingStatementV11.describes graph model {} [] {} {} scope = true := kernel_rfl%\n"
    source = "theorem bad : rankedOf graph model 0 = .ok (settings, {{ _root_.ranked with {} }}) := kernel_rfl%\n"
    run = "theorem bad : {0}Run context rankHint ranked {{ rank with {0} := ⟨{1}, []⟩ }} 0 0 0 0 = true := kernel_rfl%\n"
    found = [rejected(m, f"Bad{i}", label, head + text, mismatch) for i, (m, label, text) in enumerate([
        (model, "a claim with another helper", claims.format(".Full", '{ settings with helper := "hum" }', "ranked.source")),
        (model, "a claim with another goal", claims.format(".Full", "settings", '{ ranked.source with to_ := "kept" }')),
        (model, "a claim about a ranking that is not there", claims.format(".Full", "settings", "{ ranked.source with index := 1 }")),
        (second, "a Full claim beside a second ranking", claims.format(".Full", "settings", "ranked.source")),
        (second, "a claim that forgets the second property",
         claims.format('(.Projected ("rankings", 5) [])', "settings", "ranked.source")),
        (model, "a goal in the place of the region", source.format("from_ := _root_.ranked.to_")),
        (model, "a region in the place of the goal", source.format("to_ := _root_.ranked.from_")),
        (model, "a predicate in the place of the rank", source.format("rank := _root_.ranked.from_")),
        (model, "another action as the helper", source.format("helper := _root_.ranked.helper + 1")),
        (model, "a table that the loader does not link", source.format("table := context.base.prog")),
        (model, "a hint that brings its own table", "theorem bad : ({ hint with steps := context.base.prog } : Hint).steps = "
         "_root_.ranked.table := kernel_rfl%\n"),
        (model, "states that are said not to wait", run.format("rest", ".done (.leaf (.idle .leaf .leaf))")),
        (model, "steps that are not looked at", run.format("near", ".off")),
        (model, "steps of the helper that are not looked at", run.format("help", ".off")),
    ])]
    claim = model.statement()
    model.module("ByNothing", head + f"theorem bad (h : {claim}) : {claim} := h\n")
    model.module("BySafety", head + "theorem bad : SafeC graph model scope := safeC_of_liveK "
                 "(Sym.live hint quots around same_scope starts steps from_source rfl ranks)\n")
    model.module("ByWriter", f"import Proof\nimport RankHint\n{HEADER}\ntheorem bad : {claim} := _root_.result\n")
    for name, label, message in [("ByNothing", "a claim that goes through nothing", "does not use"),
                                 ("BySafety", "a claim about the states alone", "does not use"),
                                 ("ByWriter", "a proof that imports the writers", "search or second reader")]:
        found.append(rejected(model, f"Audit{name}", label, f"import {name}\nimport RankAudit\n{HEADER}\n"
                              '#eval auditRank `bad [] "bad"\n', message))
    return found


def main() -> None:
    if sys.argv[1:2] == ["--projected"]:
        build, lean, dump = (Path(x).resolve() for x in sys.argv[2:])
        projected(build, lean, dump)
        return
    paths = {k: Path(x).resolve() for k, x in zip((*rank["NAMES"], "spock"), sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    projected(paths["build"], paths["lean"], paths["dump"])
    row = {sym["named"](r): r for r in sym["v11"]["table"](HERE / "targets.tsv")}[TARGET]
    with ThreadPoolExecutor(limited(3)) as pool:
        good = [pool.submit(holds, paths, case) for case in HOLD]
        rest = [pool.submit(breaks, paths, case) for case in BREAK]
        rest += [pool.submit(mutant, paths, row, i) for i in range(len(MUTANTS))]
        rest += [pool.submit(refused, paths, row, case) for case in REFUSED]
    failed = [str(e) for job in (*good, *rest) if (e := job.exception())]
    if failed:
        raise SystemExit("\n\n".join(failed))
    lines = [job.result()[0] for job in good] + [job.result() for job in rest]
    lines += wrong(good[0].result()[1], good[3].result()[1])
    (paths["out"] / "controls.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(lines), "ranking controls passed")


if __name__ == "__main__":
    main()

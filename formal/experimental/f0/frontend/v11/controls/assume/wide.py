"""The corpus models whose assumptions are too much for one proof: stones, transitive_closure, reachability_test
and model_2 of car_talk_puzzle.

    python3 -B wide.py BUILD OUT LEAN DUMP [MODULE ...]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. Each assumption that is written in WIDE
quantifies over the values of a domain. This proves its body at every value, SIZE values to a module, then that the
domain is those values and no other, and then V11AssumeWide.lean, which has the claims. The kernel evaluates
everything under the budgets of V11Core, and a domain past budgetSet has no such proof. Any module that fails is a
failure of the run. With MODULE, only those of WIDE or TABLES are proved, and there are no claims.

model_2 of car_talk_puzzle keeps 27 of 50625 tables, which are past budgetSet. Its modules use the rule for tables
(V11AssumeRules.sift): each evaluates the filter at 225 tables for each of 15 theorems, one table at a time, and no
module has the set of all tables. Then each of the 27 is proved to be a solution or none, with no fault.

One Lean process may use MEMORY megabytes, as in ../../build.py. The domain of stones needs more (see WIDE).
"""
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import HEADER, ROOT  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

MEMORY, JOBS = 8000, 12


@dataclass(frozen=True)
class Wide:
    """An assumption, the quantifier in it that is taken apart, and how."""
    module: str
    theorem: str
    context: str
    graph: str
    model: str
    index: int
    function: int
    count: int  # the values that are proved one by one: all of them, or those before the witness
    size: int
    total: int
    outer: int = 0  # the values of the quantifier around it, of which the last is taken apart
    exists: bool = False
    memory: int = MEMORY


CLOSURE = ("closureContext", "transitive_closure", "up_to_three")
REACH = ("reachabilityContext", "reachability_test", "all_graphs")
WIDE = [
    Wide("RunsSolution", "runs_solution", "stonesContext", "stones", "forty_pounds", 1, 4, 42, 7, 478, exists=True,
         memory=12000),
    Wide("RunsAgree", "runs_agree", *CLOSURE, 0, 12, 512, 8, 512, outer=4),
    Wide("RunsReaches", "runs_reaches", *CLOSURE, 1, 13, 512, 8, 512, outer=4),
    Wide("RunsLemma0", "runs_lemma_0", *REACH, 0, 10, 512, 16, 512),
    Wide("RunsLemma1", "runs_lemma_1", *REACH, 1, 11, 512, 8, 512),
    Wide("RunsLemma2", "runs_lemma_2", *REACH, 2, 12, 512, 8, 512),
]
# model_2 of car_talk_puzzle: functions 2, 5 and 9 are breaks, all_solutions and model_2_prints.
TABLES = "RunsModel2"
WEIGHTS, SOLVED_SIZE = 15, 3
CAR = '"car_talk_puzzle.json" "model_2"'
PARTITIONS = [(a, b, c, d) for a, b, c, d in product(range(1, WEIGHTS + 1), repeat=4)
              if a <= b <= c <= d and a + b + c + d == WEIGHTS]
SOLUTIONS = [(1, 1, 3, 10), (1, 1, 4, 9), (1, 1, 5, 8), (1, 2, 2, 10), (1, 2, 3, 9), (1, 2, 4, 8), (1, 2, 5, 7),
             (1, 2, 6, 6), (1, 3, 3, 8), (1, 3, 4, 7), (1, 3, 5, 6)]
Result = tuple[str, bool, float, str]


def compiled(d: Path, build: Path, lean: Path, name: str, text: str, memory: int = MEMORY) -> Result:
    (d / f"{name}.lean").write_text(text)
    start = time.monotonic()
    r = subprocess.run([lean, "-j1", f"-M{memory}", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env={"LEAN_PATH": f"{d}:{build / 'lib'}", "PATH": "/usr/bin:/bin"})
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return name, r.returncode == 0, time.monotonic() - start, (r.stdout + r.stderr)[:300]


def head(*imports: str) -> str:
    return "".join(f"import {m}\n" for m in imports) + HEADER + "namespace F0.V11.AssumeWide\n"


def picks(w: Wide) -> str:
    return f'"{w.graph}.json" "{w.model}" {w.index} [{w.outer - 1 if w.outer else ""}]'


def goal(w: Wide, start: int, count: int) -> str:
    env = f"[.int {w.outer - 1}]" if w.outer else "[]"
    fuel = 1021 if w.outer else 1022
    return (f"{'Never' if w.exists else 'Every'} {w.context}.prog {fuel} {env} (body% {picks(w)}) "
            f"(values% {picks(w)} {start} {count})")


def pieces(w: Wide) -> list[tuple[str, str]]:
    return [(f"{w.module}Piece{a}", head("V11AssumeParts") + f"theorem {w.theorem}_{a} : {goal(w, a, w.size)} :=\n"
             "  .of kernel_rfl%\nend F0.V11.AssumeWide\n") for a in range(0, w.count, w.size)]


def whole(w: Wide) -> str:
    """The pieces in order are the whole domain, so the assumption is true."""
    starts = range(0, w.count, w.size)
    env, fuel = (f"[.int {w.outer - 1}]", 1021) if w.outer else ("[]", 1022)
    listed = [f"values% {picks(w)} {a} {w.size}" for a in starts]
    values = " ++ (".join(f"({x})" for x in listed) + ")" * (len(listed) - 1)
    joined = "".join(f"{w.theorem}_{a}.append (" for a in starts[:-1])
    joined += f"{w.theorem}_{starts[-1]}" + ")" * (len(starts) - 1)
    text = head("V11AssumeParts", *(name for name, _ in pieces(w)))
    if w.exists:
        text += f"""def {w.theorem}_witness : V := (values% {picks(w)} {w.count} 1).head!
def {w.theorem}_rest : List V := values% {picks(w)} {w.count + 1} {w.total - w.count - 1}
theorem {w.theorem}_domain : eval {w.context}.prog {fuel} {env} (domain% {picks(w)}) =
    .ok (.list (({values}) ++ {w.theorem}_witness :: {w.theorem}_rest)) := kernel_rfl%
theorem {w.theorem}_found : eval {w.context}.prog {fuel} ({w.theorem}_witness :: {env})
    (body% {picks(w)}) = .ok (.bool true) := kernel_rfl%
theorem {w.theorem} : eval {w.context}.prog budget [] (.call {w.function} []) = .ok (.bool true) :=
  (eval_nullary rfl).trans (eval_exists {w.theorem}_domain ({joined}) {w.theorem}_found)
"""
        return text + "end F0.V11.AssumeWide\n"
    text += f"""theorem {w.theorem}_domain : eval {w.context}.prog {fuel} {env} (domain% {picks(w)}) =
    .ok (.list ({values})) := kernel_rfl%
theorem {w.theorem}_part : eval {w.context}.prog {fuel + 1} {env}
    (.all (domain% {picks(w)}) (body% {picks(w)})) = .ok (.bool true) := eval_all {w.theorem}_domain ({joined})
"""
    proof = f"{w.theorem}_part"
    if w.outer:
        around = f'"{w.graph}.json" "{w.model}" {w.index} []'
        proof = "(eval_all (xs := [" + ", ".join(f".int {n}" for n in range(w.outer)) + "]) "
        proof += f"(d := domain% {around}) (b := body% {around}) kernel_rfl% "
        proof += "".join("(.cons kernel_rfl% " for _ in range(w.outer - 1)) + f"(.cons {w.theorem}_part .nil)"
        proof += ")" * (w.outer - 1) + ")"
    text += f"""theorem {w.theorem} : eval {w.context}.prog budget [] (.call {w.function} []) = .ok (.bool true) :=
  (eval_nullary rfl).trans {proof}
"""
    return text + "end F0.V11.AssumeWide\n"


def columns(start: int) -> str:
    """The keys of maps(pieces(), 1..=15) from place `start` on."""
    return "[" + ", ".join(f"column% {CAR} 2 {i}" for i in range(start, 4)) + "]"


def sifted(names: list[str]) -> str:
    """The proof for a column from the proofs for its entries."""
    return "".join(f"(sift_cons {n} " for n in names) + "sift_nil" + ")" * len(names)


def table_pieces() -> list[tuple[str, str]]:
    """What the filter keeps of the tables, one module for each weight of the first piece."""
    texts = []
    for i in range(WEIGHTS):
        text = head("V11AssumeBreaks")
        for j in range(WEIGHTS):
            text += (f"theorem breaks_{i}_{j} : sift breaksKeep {columns(2)} (([] ++ [entry% {CAR} 2 0 {i}]) ++ "
                     f"[entry% {CAR} 2 1 {j}]) =\n    .ok (kept% {CAR} 2 1016 [{i}, {j}]) := kernel_rfl%\n")
        text += (f"theorem breaks_{i} : sift breaksKeep {columns(1)} ([] ++ [entry% {CAR} 2 0 {i}]) =\n"
                 f"    .ok (kept% {CAR} 2 1016 [{i}]) :=\n"
                 f"  {sifted([f'breaks_{i}_{j}' for j in range(WEIGHTS)])}.trans kernel_rfl%\n")
        texts.append((f"RunsBreaks{i}", text + "end F0.V11.AssumeWide\n"))
    return texts


def solved_pieces() -> list[tuple[str, str]]:
    """Which of the breaks are solutions. A fault or a gap at one of the others would be no `.list []`."""
    texts = []
    for a in range(0, len(PARTITIONS), SOLVED_SIZE):
        text = head("V11AssumeBreaks")
        for i, p in list(enumerate(PARTITIONS))[a:a + SOLVED_SIZE]:
            table = "table " + " ".join(map(str, p))
            text += (f"theorem solves_{i} : solves ({table}) = .ok (.list [{table if p in SOLUTIONS else ''}]) := "
                     "kernel_rfl%\n")
        texts.append((f"RunsSolved{a}", text + "end F0.V11.AssumeWide\n"))
    return texts


def tables() -> str:
    """The pieces together: breaks(), all_solutions() and the assumption."""
    ints = lambda n: "[" + ", ".join(f".int {k}" for k in range(1, n + 1)) + "]"  # noqa: E731
    text = head("V11AssumeBreaks", *(name for name, _ in [*table_pieces(), *solved_pieces()]))
    solved = "".join(f"(gather_cons solves_{i} " for i in range(len(PARTITIONS)))
    return text + f"""/-- Of all the tables, the filter keeps the partitions. It is defined at every one of them. -/
theorem breaks_kept : sift breaksKeep {columns(0)} [] = .ok partitions :=
  {sifted([f"breaks_{i}" for i in range(WEIGHTS)])}.trans kernel_rfl%
theorem runs_breaks : evalU carContext.prog 1017 [] (.call 2 []) = .ok (.list partitions) :=
  (evalU_nullary rfl).trans ((evalU_op (collect_maps (keys := {ints(4)}) (vals := {ints(WEIGHTS)})
    kernel_rfl% kernel_rfl% rfl breaks_kept)).trans kernel_rfl%)
/-- Of the partitions, the solutions are these, and the others are refused without a fault. -/
theorem partitions_solved : gather solves partitions = .ok solutions :=
  ({solved}(rfl : gather solves [] = .ok []){")" * len(PARTITIONS)}).trans kernel_rfl%
theorem runs_solutions : evalU carContext.prog 1020 [] (.call 5 []) = .ok (.list solutions) :=
  (evalU_nullary rfl).trans ((evalU_op (evalU_collect runs_breaks partitions_solved)).trans kernel_rfl%)
/-- What model_2_prints compares with its list. -/
theorem printed : evalU carContext.prog 1022 [] (operand% {CAR} 9 0) = .ok (.list sequences) :=
  (evalU_op (evalU_collect (ys := sequences) runs_solutions kernel_rfl%)).trans kernel_rfl%
theorem runs_model_2 : evalU carContext.prog budget [] (.call 9 []) = .ok (.bool true) :=
  (evalU_nullary rfl).trans ((evalU_op2 printed rfl).trans kernel_rfl%)
end F0.V11.AssumeWide
"""


def main() -> None:
    build, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:5])
    chosen = [w for w in WIDE if not sys.argv[5:] or w.module in sys.argv[5:]]
    car = not sys.argv[5:] or TABLES in sys.argv[5:]
    if unknown := set(sys.argv[5:]) - {TABLES, *(w.module for w in WIDE)}:
        raise SystemExit(f"no such modules: {sorted(unknown)}")
    out.mkdir(parents=True)
    for graph in sorted({"car_talk_puzzle", *(w.graph for w in WIDE)}):
        (out / f"{graph}.json").write_bytes(subprocess.run([dump, f"spock/specs/{graph}.spock"], cwd=ROOT, check=True,
                                                           capture_output=True, timeout=60).stdout)
    results: list[Result] = []

    def note(r: Result) -> Result:
        results.append(r)
        print(f"{'ok' if r[1] else 'FAILED'}\t{r[0]}\t{r[2]:.1f}s\t{'' if r[1] else r[3]}", flush=True)
        return r

    def run(name: str, text: str, memory: int = MEMORY) -> Result:
        return note(compiled(out, build, lean, name, text, memory))

    start = time.monotonic()
    shared = ["V11AssumeParts"] * bool(chosen) + ["V11AssumeBreaks"] * car
    if not all([run(name, (LANE / f"{name}.lean").read_text())[1] for name in shared]):
        raise SystemExit("no contexts")
    with ThreadPoolExecutor(limited(JOBS)) as pool:
        broken = [pool.submit(run, *p) for p in [*table_pieces(), *solved_pieces()]] if car else []
        todo = {w.module: [pool.submit(run, *p) for p in pieces(w)] for w in chosen}
        good = [w for w in chosen if all(f.result()[1] for f in todo[w.module])]
        list(pool.map(lambda w: run(w.module, whole(w), w.memory), good))
        if car and all(f.result()[1] for f in broken):
            run(TABLES, tables())
    if car and len(chosen) == len(WIDE) and all(r[1] for r in results):
        text = (LANE / "V11AssumeWide.lean").read_text()
        if run("V11AssumeWide", text)[1]:
            names = [n for m in ("V11AssumeParts", "V11AssumeBreaks", "V11AssumeWide")
                     for n in re.findall(r"^theorem (\w+)", (LANE / f"{m}.lean").read_text(), re.M)]
            # Those that are about a model must use its reader. The others are about what a function comes to.
            read = ("Bound", "_checked", "_claim", "_no_states")
            audit = "import V11AssumeWide\nimport V11Audit\n" + "".join(
                f'#eval auditRoot ``F0.V11.AssumeWide.{n} [{"``F0.V11.readA" if n.endswith(read) else ""}] "{n}"\n'
                for n in names)
            note(compiled(out, build, lean, "V11AssumeWideAudit", audit))
            log = " ".join((out / "V11AssumeWideAudit.log").read_text().split())
            seen = re.findall(r"AUDIT ([\w.]+): axioms \[[^\]]*\], legacy 0/0, search 0/0", log)
            note(("audited theorems", sorted(seen) == sorted(f"F0.V11.AssumeWide.{n}" for n in names), 0.0, str(seen)))
    bad = [r[0] for r in results if not r[1]]
    print(f"{len(results) - len(bad)} of {len(results)} modules and audits pass, {time.monotonic() - start:.0f}s")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()

"""The corpus models whose assumptions are too much for one proof: stones, transitive_closure, reachability_test.

    python3 -B wide.py BUILD OUT LEAN DUMP [MODULE ...]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. Each assumption that is written in WIDE
quantifies over the values of a domain. This proves its body at every value, SIZE values to a module, then that the
domain is those values and no other, and then V11AssumeWide.lean, which has the claims. The kernel evaluates
everything under the budgets of V11Core, and a domain past budgetSet has no such proof. Any module that fails is a
failure of the run. With MODULE, only those of WIDE are proved, and there are no claims.

One Lean process may use MEMORY megabytes, as in ../../build.py. The domain of stones needs more (see WIDE).
"""
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import HEADER, ROOT  # noqa: E402

MEMORY, JOBS = 6000, 12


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


def main() -> None:
    build, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:5])
    chosen = [w for w in WIDE if not sys.argv[5:] or w.module in sys.argv[5:]]
    out.mkdir(parents=True)
    for graph in sorted({w.graph for w in WIDE}):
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
    if not run("V11AssumeParts", (LANE / "V11AssumeParts.lean").read_text())[1]:
        raise SystemExit("no contexts")
    with ThreadPoolExecutor(JOBS) as pool:
        todo = {w.module: [pool.submit(run, *p) for p in pieces(w)] for w in chosen}
        good = [w for w in chosen if all(f.result()[1] for f in todo[w.module])]
        list(pool.map(lambda w: run(w.module, whole(w), w.memory), good))
    if len(chosen) == len(WIDE) and all(r[1] for r in results) and len(good) == len(WIDE):
        text = (LANE / "V11AssumeWide.lean").read_text()
        if run("V11AssumeWide", text)[1]:
            names = [n for m in ("V11AssumeParts", "V11AssumeWide")
                     for n in re.findall(r"^theorem (\w+)", (LANE / f"{m}.lean").read_text(), re.M)]
            audit = "import V11AssumeWide\nimport V11Audit\n" + "".join(
                f'#eval auditRoot ``F0.V11.AssumeWide.{n} [``F0.V11.readA] "{n}"\n' for n in names)
            note(compiled(out, build, lean, "V11AssumeWideAudit", audit))
            log = " ".join((out / "V11AssumeWideAudit.log").read_text().split())
            seen = re.findall(r"AUDIT ([\w.]+): axioms \[[^\]]*\], legacy 0/0, search 0/0", log)
            note(("audited theorems", sorted(seen) == sorted(f"F0.V11.AssumeWide.{n}" for n in names), 0.0, str(seen)))
    bad = [r[0] for r in results if not r[1]]
    print(f"{len(results) - len(bad)} of {len(results)} modules and audits pass, {time.monotonic() - start:.0f}s")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()

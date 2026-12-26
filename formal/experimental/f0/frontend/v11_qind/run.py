"""Experimental source-bound induction of quantified temporal properties."""

import json
import runpy
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TWO = HERE.parent / "v11_twostate"
PROGRESS = HERE.parent / "v11_progress"
two = runpy.run_path(str(TWO / "run.py"))
Lane = two["Lane"]
ROOT = two["ROOT"]
MODULES = {
    TWO: ["V11Two", "V11TwoCert", "V11TwoQuote"],
    PROGRESS: ["Progress", "ProgressSchedule"],
    HERE: ["QActions", "QRead", "QType", "QOp", "QTotal", "QCheck", "QProof", "QQuote",
           "QBranches", "QShared", "QExclusions", "QDelta", "QDrain", "QStage", "QRestricted", "QGrouped", "QRegion", "QInfer",
           "QStages", "QPairs", "QLearn", "QWindows", "QFall", "QRecur", "QPlan", "QTrace", "QWriter"],
}
NEEDS = ["F0.V11.QInd.read", "F0.V11.readB", "F0.V11.judgedOfTwo"]
ROOT_NAME = "F0.V11.QInd.Result.result"


def library(lane: Lane) -> None:
    for directory, modules in MODULES.items():
        for name in modules:
            code, log = lane.compile(lane.lib, name, (directory / f"{name}.lean").read_text())
            if code:
                raise SystemExit(f"failed to compile {name}\n{log}")


def parts(name: str, test: str, count: int) -> str:
    """A fresh declaration lets the kernel release its cache after each branch."""
    lines = []
    tail = "kernel_rfl%"
    for i in reversed(range(count)):
        lines.append(f"theorem {name}{i} : (({name}.drop {i}).head?.map {test}).getD false = true := kernel_rfl%")
        tail = f"(check_cons {name}{i} {tail})"
    lines.append(f"theorem {name}_all : ({name}.drop 0).all {test} = true := {tail}")
    return "\n".join(lines)


def copies(links: list[int | None]) -> str:
    indices = ", ".join("none" if i is None else f"some {int(i)}" for i in links)
    term = "True.intro"
    for i in reversed(links):
        step = "kernel_rfl%" if i is None else "⟨kernel_rfl%,kernel_rfl%,kernel_rfl%⟩"
        term = f"⟨{step},{term}⟩"
    return f"theorem copies : Copies b p f fair [{indices}] := {term}"


def alignment(links: list[int | None]) -> str:
    if None in links:
        raise ValueError("expected every fairness branch to be linked")
    term = "True.intro"
    for _ in links:
        term = f"⟨⟨kernel_rfl%,kernel_rfl%,kernel_rfl%⟩,{term}⟩"
    return term


def stage_proof(header: str, request: str, steps: int, path: Path) -> str:
    proposal = json.loads(path.read_text())
    file = json.dumps(path.name)
    source = "import QStages\n" + header + """
theorem tables : common p.prog f.table = common f.table p.prog := kernel_rfl%
"""
    cases = range(proposal["cases"])
    for i in cases:
        source += f"""
def b{i} : Box := ⟨b.shape, sym% {file} "dom{i}"⟩
namespace Case{i}
def q := (slice pair.1 b{i}).base
def r : Restriction := ⟨sym% {file} "pairs{i}", [], sym% {file} "stages{i}"⟩
def a : MatchPlan := ⟨sym% {file} "fuel{i}", sym% {file} "links{i}"⟩
theorem basic : b{i}.basic q j = true := kernel_rfl%
theorem start : q.starts.all (b{i}.initial r) = true := kernel_rfl%
theorem linked : Aligned (b{i}.next q) a.fuel (b{i}.grouped f) a.links :=
  {alignment(proposal[f"links{i}"])}
theorem advances : b{i}.staged f r j = true := kernel_rfl%
def indexed := (b{i}.next q).zipIdx
def valid := b{i}.runAt r q f a
{parts("indexed", "valid", steps)}
theorem holds : (TwoContext.mk (slice pair.1 b{i}) [j]).Holds j :=
  stage_holds (t:=slice pair.1 b{i}) (b:=b{i}) (j:=j) (a:=a) basic start tables indexed_all linked advances
end Case{i}
"""
    term = "fun _ m => nomatch m"
    for i in reversed(cases):
        term = f"List.forall_mem_cons.mpr ⟨Case{i}.holds,{term}⟩"
    boxes = ", ".join(f"b{i}" for i in cases)
    return source + f"""
def boxes := [{boxes}]
theorem cover : p.starts.all (fun v => boxes.any fun d => d.accepts blank (.val v)) = true :=
  kernel_rfl%
theorem each : ∀ d ∈ boxes, (TwoContext.mk (slice pair.1 d) [j]).Holds j := {term}
theorem result : Holds {request} :=
  ⟨pair.1,pair.2,bound,kernel_rfl%,by_cases_of_start (t:=pair.1) cover each⟩
end F0.V11.QInd.Result
"""


def proof(model: str, pos: int, index: int, steps: int, actions: int, ranks: int | None,
          broken: bool, links: list[int | None] | None, region: bool, stages: Path | None) -> str:
    literal = json.dumps(model, ensure_ascii=False)
    request = f'(inputGraph% "input.json") {literal} ⟨{pos},{index}⟩'
    header = f"""import QQuote
namespace F0.V11.QInd.Result
set_option Elab.async false
set_option maxRecDepth 65536
def pair : TemporalContext × JudgedTwo := qind% "input.json" {literal} {pos} {index}
theorem bound : QInd.read {request} = some pair := kernel_rfl%
"""
    if broken:
        return header + f"""
def l : Loop V := lasso% "box.json" "{pos}.{index}"
theorem checks : (TwoContext.mk pair.1 [pair.2]).refutes pair.2 l = true := kernel_rfl%
theorem result : Broken {request} l :=
  ⟨pair.1,pair.2,bound,kernel_rfl%, TwoContext.refutes_sound checks⟩
end F0.V11.QInd.Result
"""
    header += """
def b : Box := ⟨sym% "box.json" "shape", sym% "box.json" "dom"⟩
def p := pair.1.base
def f := pair.1.fairness
def j := pair.2
def next := b.next p
def fair := b.fairJobs f
"""
    if stages is not None:
        return stage_proof(header, request, steps, stages)
    if region:
        if links is None:
            raise ValueError("missing fairness links")
        term = alignment(links)
        return "import QRegion\n" + header + f"""
def r : Restriction := ⟨sym% "box.json" "exclusions", sym% "box.json" "keys", []⟩
def a : MatchPlan := ⟨sym% "box.json" "fuel", sym% "box.json" "links"⟩
theorem setup : b.setup p f j = true := kernel_rfl%
theorem cover : b.covered j = true := kernel_rfl%
theorem start : p.starts.all (b.initial r) = true := kernel_rfl%
theorem tables : common p.prog f.table = common f.table p.prog := kernel_rfl%
theorem linked : Aligned next a.fuel (b.grouped f) a.links := {term}
def indexed := next.zipIdx
def valid := b.runAt r p f a
{parts("indexed", "valid", steps)}
theorem result : Holds {request} :=
  ⟨pair.1,pair.2,bound,kernel_rfl%,
   region_holds (t:=pair.1) (j:=j) (a:=a) setup cover start tables indexed_all linked⟩
end F0.V11.QInd.Result
"""
    if links is not None:
        return "import QShared\n" + header + f"""
theorem setup : b.setup p f j = true := kernel_rfl%
theorem tables : common p.prog f.table = common f.table p.prog := kernel_rfl%
{copies(links)}
def kept := b.shared p f j
{parts("next", "kept", steps)}
theorem result : Holds {request} :=
  ⟨pair.1,pair.2,bound,kernel_rfl%, shared_holds (t:=pair.1) (j:=j) setup tables next_all copies⟩
end F0.V11.QInd.Result
"""
    if ranks is None:
        setup = "def e := direct"
        lemma, proved = "holds", "setup"
    else:
        setup = f'''def plan : Plan := sym% "box.json" "plan"
def e := plan.extra b
def ranks := plan.measures
def supportAll := support b f plan.holders
{parts("ranks", "supportAll", ranks)}'''
        lemma = "Plan.holds"
        proved = "Bool.and_eq_true_iff.mpr ⟨setup,ranks_all⟩"
    return "import QPlan\n" + header + f"""
{setup}
theorem setup : {"b.setup" if ranks is None else "plan.setup b"} p f j = true := kernel_rfl%
def kept := b.kept p j e
def legal := b.legal p f e
{parts("next", "kept", steps)}
{parts("fair", "legal", actions)}
theorem check : {"b.check" if ranks is None else "plan.check b"} p f j = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨{proved},next_all⟩,fair_all⟩
theorem result : Holds {request} :=
  ⟨pair.1,pair.2,bound,kernel_rfl%, {lemma} (t:=pair.1) (j:=pair.2) check⟩
end F0.V11.QInd.Result
"""


def check(lane: Lane, d: Path, model: str) -> dict[tuple[int, int], str]:
    """input.json is the surface graph. Only audited theorems get 'checked'."""
    args = [lane.lean, "-j1", f"-M{two['slots'].MEMORY}", "--run", lane.lib / "QWriter.lean",
            "input.json", model, "box.json"]
    result = subprocess.run(args, cwd=d, timeout=90, env=lane.environment(d), capture_output=True, text=True)
    (d / "search.log").write_text(result.stdout + result.stderr)
    if result.returncode:
        raise SystemExit(f"no proposal: {result.stdout}{result.stderr}")
    header, *rows = result.stdout.splitlines()
    tag, n, m, ranks = header.split("\t")
    if tag != "jobs":
        raise SystemExit("missing branch counts")
    statuses = {}
    for row in rows:
        tag, x, y = row.split("\t")
        k = int(x), int(y)
        if tag == "open":
            statuses[k] = "open"
            continue
        if tag not in ("candidate", "ranked", "counterexample", "shared", "region", "staged"):
            raise SystemExit(f"unexpected writer result {tag}")
        broken = tag == "counterexample"
        count = int(ranks) if tag == "ranked" else None
        name = f"Result{k[0]}_{k[1]}"
        start = time.monotonic()
        links = None
        if tag == "region":
            links = json.loads((d / "box.json").read_text())["links"]
        elif tag == "shared":
            props = json.loads((d / "box.json").read_text())["properties"]
            links = props[f"{k[0]}.{k[1]}"]["links"]
        stages = d / f"stages{k[0]}_{k[1]}.json" if tag == "staged" else None
        source = proof(model, *k, int(n), int(m), count, broken, links, tag == "region", stages)
        try:
            code, log = lane.compile(d, name, source, seconds=240)
        except subprocess.TimeoutExpired:
            statuses[k] = "open (kernel timeout)"
            continue
        if code:
            raise SystemExit(f"kernel refused {name}\n{log[:1000]}")
        print(f"{name} kernel {time.monotonic() - start:.1f}s", flush=True)
        if broken:
            route = ["F0.V11.TwoContext.refutes_sound"]
        else:
            route = ["F0.V11.Progress.serves", "F0.V11.Progress.Ranked.eventually"]
            if tag == "staged":
                route += ["F0.V11.QInd.stage_holds", "F0.V11.QInd.by_cases_of_start",
                          "F0.V11.QInd.advance_sound", "F0.V11.QInd.stable"]
            elif tag == "region":
                route += ["F0.V11.QInd.region_holds", "F0.V11.QInd.kept_free", "F0.V11.QInd.checked_fair"]
            elif links is not None:
                route += ["F0.V11.QInd.shared_holds", "F0.V11.Sym.interp_extends"]
            elif count is not None:
                route += ["F0.V11.QInd.Plan.holds", "F0.V11.QInd.drains"]
            else:
                route.append("F0.V11.QInd.holds")
        audit = lane.audit(d, name + "Audit", [name], {ROOT_NAME: NEEDS + route})[0]
        if audit[1] != "ok":
            raise SystemExit(str(audit))
        statuses[k] = "refuted" if broken else "checked"
    return statuses


def main() -> None:
    if len(sys.argv) != 7:
        raise SystemExit("usage: run.py BUILD OUT LEAN DUMP SOURCE MODEL")
    lane = Lane(sys.argv[1:5])
    source, model = sys.argv[5:]
    library(lane)
    graph = subprocess.run([lane.dump, source], cwd=ROOT, capture_output=True, check=True, timeout=60)
    (lane.out / "input.json").write_bytes(graph.stdout)
    try:
        seen = check(lane, lane.out, model)
    except subprocess.TimeoutExpired:
        raise SystemExit("open (search timeout)")
    if not seen:
        raise SystemExit("no supported reading")
    for (pos, index), status in seen.items():
        print(f"{source}::{model}\t{pos}.{index}\t{status}")


if __name__ == "__main__":
    main()

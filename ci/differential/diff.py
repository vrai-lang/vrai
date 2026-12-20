#!/usr/bin/env python3
"""F0029 production differential: the Rust engine, production Lean and the F0029 driver on
the same exported inputs (docs/research/f0029-differential.md).

usage: diff.py run DRIVER PRODUCTION WORK [--seeds A:B] [--no-corpus] [--jobs N]
                   [--min-safe N] [--min-violation N] [--min-reached N] [--plants N]
                   [--shrink] [--shrink-budget N] [--known FILE]
       diff.py one DRIVER PRODUCTION FILE [--model M]
       diff.py coverage WORK                (print a finished run's construct table)
       diff.py static SEEDS DUMP            (constructs the generator writes; no checkers)

DRIVER is an experimental-driver-install directory (its spock binary, exporter and guarded
runner are the ones used throughout). PRODUCTION is the output of production_modules.py on
that installation. WORK must not exist.

A run writes WORK/summary.json (counts, floors, plants, coverage and provenance),
WORK/cells.jsonl (one line per case: the three outcomes and the three pairwise cells) and,
per disagreement, WORK/disagreements/KEY/ with the source and, with --shrink, the minimized
program. It exits 1 on any disagreement not listed in --known, a stale --known entry, a
missed floor, or a planted difference classified as agreement.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import backends  # noqa: E402
import compare  # noqa: E402
import coverage  # noqa: E402
import directed  # noqa: E402
import shrink as shrinker
import witness  # noqa: E402
from backends import ROOT, Tools  # noqa: E402

SPECS = ROOT / "spock" / "specs"
FIXTURES = backends.F0029 / "fixtures"
REGRESSIONS = HERE / "regressions"
# Minimized in-scope translation refusals, for the F0029 lane (refusals/README.md).
REFUSALS = HERE / "refusals"
# Controls outside the first graduation: F0029 must refuse each of them.
GRADUATION = HERE / "graduation"
# Constructs the first graduation leaves out; a decided F0029 cell on one is listed.
OUTSIDE_GRADUATION = {"set_difference", "set_intersection", "computed_range"}
# Specs the installed driver's own tests certify; small enough for every run.
SPEC_MODELS = (("lost_update.spock", "one_proc"), ("lost_update.spock", "two_procs"),
               ("channel.spock", "three_data"), ("hanoi.spock", "three_disks"),
               ("fifo.spock", "three_messages"))


@dataclass
class Case:
    key: str
    source: Path
    model: str
    origin: str
    tags: list[str] = field(default_factory=list)
    graph: dict | None = None
    graph_path: Path | None = None


def coverage_case_files(out: Path) -> list[Path]:
    """Every variant formal/experimental/f0029/coverage_cases.py writes for driver_cases."""
    import coverage_cases as c  # noqa: PLC0415 (on the F0029 path)
    files = [c.helper_choice(out, n, bound=b) for n in (1, 2) for b in (False, True)]
    files.append(c.helper_choice(out, 1, forward=True))
    files += [c.family(out), c.fixed(out), c.ordered(out), c.choices(out), c.starts(out)]
    files += [c.scalar_helper(out, f) for f in (False, True)]
    files += [c.range_writes(out, m) for m in ("exchange", "overwrite", "repeat")]
    files += [c.naturals(out, d, p) for d, p in ((1, 0), (2, 0), (1, 1))]
    files += [c.guarded_spread(out, atom=a, lock=lk) for a in (True, False) for lk in (True, False)]
    files += [c.arithmetic(out, m) for m in ("safe", "negative", "overflow", "guard", "product")]
    return files


def collect(work: Path, seeds: range, corpus: bool) -> list[Case]:
    cases: list[Case] = []
    if corpus:
        cov = work / "inputs" / "coverage"
        cov.mkdir(parents=True)
        for path in coverage_case_files(cov):
            cases.append(Case(f"cov.{path.stem}", path, "", "corpus"))
        for path in sorted(FIXTURES.glob("*.spock")):
            cases.append(Case(f"fix.{path.stem}", path, "", "corpus"))
        for name, model in SPEC_MODELS:
            cases.append(Case(f"spec.{Path(name).stem}.{model}", SPECS / name, model, "corpus"))
    for path in sorted(REGRESSIONS.glob("*.spock")):
        cases.append(Case(f"reg.{path.stem}", path, "", "regression"))
    for path in sorted(GRADUATION.glob("*.spock")):
        cases.append(Case(f"grad.{path.stem}", path, "", "graduation"))
    for path in sorted(REFUSALS.glob("*.spock")):
        cases.append(Case(f"refusal.{path.stem}", path, "", "refusal"))
    gen = work / "inputs" / "generated"
    gen.mkdir(parents=True, exist_ok=True)
    for seed in seeds:
        p = directed.generate(seed)
        path = gen / f"g{seed:05}.spock"
        path.write_text(p.source)
        cases.append(Case(f"gen.{seed:05}", path, "", "generated", sorted(p.tags)))
    return cases


def expand(tools: Tools, cases: list[Case], work: Path) -> list[Case]:
    """Export each file once; a case without a model becomes one case per model."""
    graphs = work / "graphs"
    graphs.mkdir(exist_ok=True)
    out = []
    for case in cases:
        graph = backends.export(tools, case.source)
        gpath = graphs / f"{case.key}.json"
        gpath.write_text(json.dumps(graph))
        models = [case.model] if case.model else graph["models"]
        for model in models:
            key = case.key if case.model else f"{case.key}.{model}"
            out.append(Case(key, case.source, model, case.origin, case.tags, graph, gpath))
    return out


def evaluate(tools: Tools, cases: list[Case], work: Path, jobs: int,
             cache: Path | None, production_timeout: int) -> dict[str, dict]:
    results = {c.key: {} for c in cases}
    for c in cases:
        results[c.key]["rust"] = backends.annotate(backends.rust(tools, c.source, c.model), c.graph, c.model)
    t0 = time.time()

    def prod(c: Case):
        return c.key, backends.production_one(tools, c.key, c.graph_path, c.model,
                                              work / "production" / c.key, production_timeout)

    with ThreadPoolExecutor(jobs) as pool:
        for key, o in pool.map(prod, cases):
            results[key]["production"] = o
    print(f"production: {len(cases)} cases in {time.time() - t0:.0f} s", flush=True)

    def driver(c: Case):
        return c.key, backends.f0029(tools, c.source, c.model, cache)

    t0 = time.time()
    with ThreadPoolExecutor(jobs) as pool:
        for n, (key, o) in enumerate(pool.map(driver, cases), 1):
            results[key]["f0029"] = o
            print(f"[{n}/{len(cases)}] {key}: rust {results[key]['rust']['status']}, "
                  f"production {results[key]['production']['status']}, f0029 {o['status']}", flush=True)
    print(f"f0029: {len(cases)} cases in {time.time() - t0:.0f} s", flush=True)
    for c in cases:
        if needs_witness(results[c.key], c.graph, c.model):
            results[c.key]["rust"] = validate_witness(tools, c.source, c.graph, c.model,
                                                      results[c.key]["rust"], work / "witness" / c.key, cache)
            print(f"  witness {c.key}: {results[c.key]['rust']['witness']}", flush=True)
    return results


def needs_witness(got: dict, graph: dict, model: str) -> bool:
    """Both unsafe with a different first failure, and Rust's is a user invariant."""
    cls = compare.cell(got["rust"], got["f0029"], backends.atoms_of(graph, model))["class"]
    return (cls in ("disagree:failure", "disagree:property") and got["rust"]["status"] == "violation"
            and "::" in got["rust"].get("property", ""))


def validate_witness(tools: Tools, source: Path, graph: dict, model: str, rust: dict,
                     work: Path, cache: Path | None) -> dict:
    """Rust's witness, marked validated only when F0029 certifies it on the derived program."""
    names = backends.atoms_of(graph, model)
    atoms = {k for k, (kind, _) in names.items() if kind == "a"}
    try:
        text = witness.derive(source.read_text(), graph, model, rust["property"], rust["trace"], atoms)
    except witness.Unrenderable as why:
        return {**rust, "witness": f"unrenderable: {why}"}
    work.mkdir(parents=True, exist_ok=True)
    derived = work / source.name
    derived.write_text(text)
    got = backends.f0029(tools, derived, model, cache)
    same = (got["status"] == "violation" and got.get("property") == rust["property"]
            and got.get("trace") is not None
            and backends.canonical_trace(got, backends.atoms_of(backends.export(tools, derived), model))
            == backends.canonical_trace(rust, names))
    return {**rust, "witness": "validated" if same else f"not certified: {got['status']}"}


def expectations(source: Path) -> dict[str, str]:
    """`// expect PAIR CLASS` header lines of a regression file."""
    out = {}
    for line in source.read_text().splitlines():
        if line.startswith("// expect "):
            pair, cls = line.split()[2:4]
            out[pair] = cls
    return out


def load_known(path: Path | None) -> dict[tuple[str, str], str]:
    known = {}
    if path and path.exists():
        for line in path.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                key, pair, cls, why = line.split(None, 3)
                known[(key, f"{pair} {cls}")] = why
    return known


def planted(rows: list[dict], atoms_of: dict[str, dict], limit: int) -> dict:
    """Seeded changes to agreeing outcomes; every one must be classified as a difference."""
    checked, missed = collections.Counter(), []
    for row in rows:
        for pair, target in (("rust~f0029", "f0029"), ("rust~production", "production")):
            if row["cells"].get(pair, {}).get("class") != "agree":
                continue
            left = pair.split("~")[0]
            for field_, changed in compare.plants(row["outcomes"][target]):
                if sum(checked.values()) >= limit:
                    break
                got = compare.cell(row["outcomes"][left], changed, atoms_of[row["key"]])
                checked[f"{pair} {field_}"] += 1
                if got["class"] == "agree":
                    missed.append(f"{row['key']} {pair} {field_}")
    return {"checked": dict(checked), "total": sum(checked.values()), "missed": missed}


def provenance(tools: Tools) -> dict:
    def sha(p: Path) -> str:
        return hashlib.sha256(p.read_bytes()).hexdigest()
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "ci/differential", "formal/experimental"],
                           cwd=ROOT, capture_output=True, text=True).stdout.strip()
    return {"revision": head, "dirty": bool(dirty), "spock": sha(tools.spock), "dump": sha(tools.dump),
            "driver_pins": tools.pins(),
            "generator": sha(HERE / "directed.py"), "template": sha(backends.TEMPLATE)}


def shrink_case(tools: Tools, case: Case, pair: str, cls: str, out: Path, budget: int) -> dict:
    """Minimize against the two checkers of the disagreeing pair only."""
    left, right = pair.split("~")
    scratch = Path(tempfile.mkdtemp(dir=backends.SCRATCH, prefix="cl-diff-shrink."))

    def run(text: str) -> tuple[dict, dict] | None:
        d = Path(tempfile.mkdtemp(dir=scratch))
        src = d / case.source.name
        src.write_text(text)
        try:
            graph = backends.export(tools, src)
        except (RuntimeError, ValueError):
            return None
        if case.model not in graph.get("models", []):
            return None
        (d / "graph.json").write_text(json.dumps(graph))
        got = {}
        for side in (left, right):
            if side == "rust":
                got[side] = backends.annotate(backends.rust(tools, src, case.model), graph, case.model)
            elif side == "f0029":
                got[side] = backends.f0029(tools, src, case.model)
            else:
                got[side] = backends.production(tools, [("k", d / "graph.json", case.model)], d / "p")["k"]
        return got, backends.atoms_of(graph, case.model)

    def holds(text: str) -> bool:
        r = run(text)
        return r is not None and compare.cell(r[0][left], r[0][right], r[1])["class"] == cls

    def signature(o: dict) -> tuple:
        return o["status"], o.get("property"), o.get("inductive", False)

    original = backends.rust(tools, case.source, case.model)

    def keep(text: str) -> bool:
        """Cheap: the program still loads and Rust still answers as before."""
        d = Path(tempfile.mkdtemp(dir=scratch))
        src = d / case.source.name
        src.write_text(text)
        try:
            graph = backends.export(tools, src)
        except (RuntimeError, ValueError):
            return False
        if case.model not in graph.get("models", []):
            return False
        got = backends.annotate(backends.rust(tools, src, case.model), graph, case.model)
        return signature(got) == signature(backends.annotate(original, case.graph, case.model))

    try:
        text, calls = shrinker.shrink(case.source.read_text(), holds, budget, keep)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    out.mkdir(parents=True, exist_ok=True)
    (out / f"min-{case.source.name}").write_text(text)
    return {"calls": calls, "lines": len(text.splitlines()), "file": str(out / f"min-{case.source.name}")}


def run_cmd(a) -> int:
    tools = Tools.from_dirs(a.driver.resolve(), a.production.resolve())
    work = a.work.resolve()
    work.mkdir(parents=True)
    lo, hi = (int(x) for x in a.seeds.split(":")) if a.seeds else (1, 0)
    started = time.time()
    cases = expand(tools, collect(work, range(lo, hi + 1), not a.no_corpus), work)
    keys = [c.key for c in cases]
    if len(keys) != len(set(keys)):
        raise SystemExit(f"duplicate case keys: {sorted(k for k in keys if keys.count(k) > 1)}")
    results = evaluate(tools, cases, work, a.jobs, a.cache.resolve() if a.cache else work / "f0029-cache",
                       a.production_timeout)
    known = load_known(a.known)
    rows, seen_known, regression_failures = [], set(), []
    atoms = {c.key: backends.atoms_of(c.graph, c.model) for c in cases}
    with (work / "cells.jsonl").open("w") as stream:
        for c in cases:
            cells = compare.classify(results[c.key], atoms[c.key])
            found = compare.disagreements(cells)
            expected = expectations(c.source) if c.origin == "regression" else {}
            mismatched = [f"{c.key} {p} expected {e}, got {cells[p]['class']}"
                          for p, e in expected.items() if cells.get(p, {}).get("class") != e]
            regression_failures.extend(mismatched)
            new = [d for d in found if (c.key, d) not in known and d.split(" ", 1)[1] != expected.get(d.split(" ", 1)[0])]
            seen_known |= {(c.key, d) for d in found if (c.key, d) in known}
            row = {"key": c.key, "origin": c.origin, "model": c.model, "source": str(c.source),
                   "tags": c.tags, "outcomes": results[c.key], "cells": cells,
                   "constructs": sorted(coverage.constructs(c.graph, c.model)),
                   "disagreements": found, "new": new}
            rows.append(row)
            stream.write(json.dumps(row) + "\n")
    # A listed entry is stale when its case ran and no longer shows that difference.
    ran = {r["key"] for r in rows}
    stale = sorted(f"{k} {d}" for k, d in known if k in ran and (k, d) not in seen_known)
    graduation = sorted(f"{r['key']} f0029 {r['outcomes']['f0029']['status']} on "
                        + ",".join(sorted(OUTSIDE_GRADUATION & set(r["constructs"])))
                        for r in rows if OUTSIDE_GRADUATION & set(r["constructs"])
                        and r["outcomes"]["f0029"]["status"] in backends.DECIDED)
    by_class = {pair: dict(collections.Counter(r["cells"][pair]["class"] for r in rows))
                for pair in ("rust~f0029", "rust~production", "production~f0029")}
    notes = collections.Counter(n for r in rows for c in r["cells"].values() for n in c.get("notes", []))
    statuses = {b: dict(collections.Counter(r["outcomes"][b]["status"] for r in rows))
                for b in ("rust", "production", "f0029")}
    certified = collections.Counter(
        "safe" if r["outcomes"]["f0029"]["status"] == "safe" else "violation"
        for r in rows if r["cells"]["rust~f0029"]["class"] == "agree")
    reached = [{"constructs": r["constructs"], "origin": "corpus" if r["origin"] != "generated" else "generated",
                "reached": r["cells"]["rust~f0029"]["class"] == "agree"
                or r["cells"]["rust~f0029"]["class"].startswith("disagree")} for r in rows]
    table = coverage.table(reached)
    plants = planted(rows, atoms, a.plants)
    floors = {"certified_safe": [certified["safe"], a.min_safe],
              "certified_violation": [certified["violation"], a.min_violation],
              "constructs_reached": [sum(1 for v in table.values() if v["reached"]), a.min_reached],
              "plants": [plants["total"], min(a.plants, 1)]}
    missed_floors = [k for k, (got, want) in floors.items() if got < want]
    new = [f"{r['key']} {d}" for r in rows for d in r["new"]]
    minimized = {}
    if a.shrink:
        for r in rows:
            for d in r["new"]:
                pair, cls = d.split(" ", 1)
                if not cls.startswith("disagree"):
                    continue
                case = next(c for c in cases if c.key == r["key"])
                out = work / "disagreements" / r["key"]
                print(f"shrinking {r['key']} {d}", flush=True)
                minimized[f"{r['key']} {d}"] = shrink_case(tools, case, pair, cls, out, a.shrink_budget)
    for r in rows:
        if r["disagreements"]:
            out = work / "disagreements" / r["key"]
            out.mkdir(parents=True, exist_ok=True)
            shutil.copy(r["source"], out / Path(r["source"]).name)
            (out / "outcomes.json").write_text(json.dumps(r, indent=1))
    summary = {"cases": len(rows), "origins": dict(collections.Counter(r["origin"] for r in rows)),
               "seeds": a.seeds, "statuses": statuses, "cells": by_class, "notes": dict(notes),
               "certified_agreeing": dict(certified), "floors": floors, "missed_floors": missed_floors,
               "plants": plants, "disagreements": new, "known": sorted(f"{k} {d}" for k, d in seen_known),
               "stale_known": stale, "regression_failures": regression_failures,
               "graduation": graduation,
               "refusals": sorted(f"{r['key']} f0029 {r['outcomes']['f0029']['status']}"
                                  for r in rows if r["origin"] == "refusal"),
               "expected_regressions": sorted(f"{r['key']} {d}" for r in rows if r["origin"] == "regression"
                                              for d in r["disagreements"] if d not in r["new"]),
               "minimized": minimized, "coverage": table,
               "zero_reach": [k for k, v in table.items() if not v["reached"]],
               "seconds": round(time.time() - started), "provenance": provenance(tools)}
    (work / "summary.json").write_text(json.dumps(summary, indent=1))
    print_summary(summary)
    ok = (not new and not stale and not missed_floors and not plants["missed"] and not regression_failures
          and not (a.require_graduation and graduation))
    return 0 if ok else 1


def print_summary(s: dict) -> None:
    print(f"\n{s['cases']} cases {s['origins']}, {s['seconds']} s")
    for b, counts in s["statuses"].items():
        print(f"  {b:10} {counts}")
    for pair, counts in s["cells"].items():
        print(f"  {pair:17} {counts}")
    print(f"  notes {s['notes']}")
    print(f"  floors {s['floors']} missed {s['missed_floors']}")
    print(f"  plants {s['plants']['total']} checked, missed {s['plants']['missed']}")
    print_coverage(s["coverage"])
    for d in s["disagreements"]:
        print(f"  DISAGREE {d}")
    for d in s["stale_known"]:
        print(f"  STALE {d}")
    for d in s["expected_regressions"]:
        print(f"  EXPECTED {d}")
    for d in s["regression_failures"]:
        print(f"  REGRESSION {d}")
    for d in s.get("graduation", []):
        print(f"  GRADUATION {d}")
    for d in s.get("refusals", []):
        print(f"  REFUSAL {d}")


def print_coverage(table: dict) -> None:
    reached = sum(1 for v in table.values() if v["reached"])
    print(f"  constructs reached {reached}/{len(table)}")
    for k, v in table.items():
        flag = "" if v["reached"] else "  <- zero reach"
        print(f"    {k:20} present {v['present']:4} reached {v['reached']:4} "
              f"(generated {v['reached_generated']}, corpus {v['reached_corpus']}){flag}")


def one_cmd(a) -> int:
    tools = Tools.from_dirs(a.driver.resolve(), a.production.resolve())
    src = a.file.resolve()
    graph = backends.export(tools, src)
    work = Path(tempfile.mkdtemp(dir=backends.SCRATCH, prefix="cl-diff-one."))
    (work / "graph.json").write_text(json.dumps(graph))
    for model in [a.model] if a.model else graph["models"]:
        got = {"rust": backends.annotate(backends.rust(tools, src, model), graph, model),
               "production": backends.production(tools, [("k", work / "graph.json", model)], work / model)["k"],
               "f0029": backends.f0029(tools, src, model)}
        if needs_witness(got, graph, model):
            got["rust"] = validate_witness(tools, src, graph, model, got["rust"], work / model / "witness", None)
        cells = compare.classify(got, backends.atoms_of(graph, model))
        print(json.dumps({"model": model, "outcomes": got, "cells": cells,
                          "constructs": sorted(coverage.constructs(graph, model))}, indent=1))
    return 0


def static_cmd(a) -> int:
    lo, hi = (int(x) for x in a.seeds.split(":"))
    rows = []
    with tempfile.TemporaryDirectory(dir=backends.SCRATCH) as d:
        for seed in range(lo, hi + 1):
            p = directed.generate(seed)
            src = Path(d) / f"g{seed}.spock"
            src.write_text(p.source)
            out = subprocess.run([str(a.dump), src.name], cwd=d, capture_output=True, text=True)
            if out.returncode != 0:
                print(f"seed {seed}: exporter failed", file=sys.stderr)
                return 1
            rows.append({"constructs": set().union(*(coverage.constructs(json.loads(out.stdout), m)
                                                     for m in p.models)),
                         "reached": False, "origin": "generated"})
    table = coverage.table(rows)
    print(f"{hi - lo + 1} generated programs (presence only, no checker run)")
    for k, v in table.items():
        print(f"  {k:20} {v['present']}" + ("  <- never written" if not v["present"] else ""))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("driver", type=Path)
    r.add_argument("production", type=Path)
    r.add_argument("work", type=Path)
    r.add_argument("--seeds", default="")
    r.add_argument("--no-corpus", action="store_true")
    r.add_argument("--jobs", type=int, default=1)
    r.add_argument("--require-graduation", action="store_true",
                   help="fail when F0029 decides a case that uses a construct outside the first graduation")
    r.add_argument("--production-timeout", type=int, default=120,
                   help="seconds for one interpreted production verdict; over it the cell is refused")
    r.add_argument("--min-safe", type=int, default=0)
    r.add_argument("--min-violation", type=int, default=0)
    r.add_argument("--min-reached", type=int, default=0)
    r.add_argument("--plants", type=int, default=200)
    r.add_argument("--shrink", action="store_true")
    r.add_argument("--shrink-budget", type=int, default=40)
    r.add_argument("--known", type=Path, default=HERE / "known.txt")
    r.add_argument("--cache", type=Path, help="reuse raw F0029 answers across runs (keyed by pins, source, model)")
    o = sub.add_parser("one")
    o.add_argument("driver", type=Path)
    o.add_argument("production", type=Path)
    o.add_argument("file", type=Path)
    o.add_argument("--model")
    c = sub.add_parser("coverage")
    c.add_argument("work", type=Path)
    s = sub.add_parser("static")
    s.add_argument("seeds")
    s.add_argument("dump", type=Path)
    a = ap.parse_args()
    if a.cmd == "run":
        return run_cmd(a)
    if a.cmd == "one":
        return one_cmd(a)
    if a.cmd == "coverage":
        print_coverage(json.loads((a.work / "summary.json").read_text())["coverage"])
        return 0
    return static_cmd(a)


if __name__ == "__main__":
    sys.exit(main())

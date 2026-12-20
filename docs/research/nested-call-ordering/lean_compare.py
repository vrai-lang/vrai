#!/usr/bin/env python3
"""Compare the Lean IR evaluator with the Rust engine on the nested-call fixtures.

usage: lean_compare.py SPOCK_BINARY REPO_ROOT WORKDIR [--no-lean]

Per fixture, Rust's recorded result (observed.tsv, from run_rust.py) is compared with the
Lean evaluator's (`spockir walks` on the IR from `spock check --ir-json`: the start
state's successors, then each successor's invariants) on four dimensions:

  category   ok / error / invariant (the observable outcome)
  identity   for an error, the fault (overflow or division by zero; a Lean error carries
             no span, so the fault stands for the site, and the fixtures give each site
             its own fault); for an invariant, its name is not compared (one per fixture)
  trace      the states of the failing trace, by their n
  emitted    how many successors were produced up to and including the first problem

A fixture with a difference in category is an OUTCOME disagreement; one that differs only
in identity, trace or emitted is a DIAGNOSTIC disagreement. Exit 1 when any fixture
disagrees on any dimension, when a certificate is issued for a failing check, or when a
certificate issued for an admitted fixture is refused by `spockworld`. The prediction column
is information only.

Certification: for each fixture under cert/ the script runs `spock check --certificate` and,
if a certificate is written, `lake exe spockworld CERT OUT` (formal/Cert).

Runs `lake build spockir spockworld` first: a host-side step for Ops.
"""
import json
import subprocess
import sys
from pathlib import Path

MAX = 2**63 - 1
OVER, ZERO = "integer overflow", "division by zero"

# Start state n and the Lean outcome predicted from collect/stepD (information only).
PREDICT = {
    "caller_fault_first": (MAX, "error", OVER),
    "reversed_arms": (MAX, "error", OVER),
    "no_callee_fault": (MAX, "error", ZERO),
    "no_caller_fault": (MAX, "error", OVER),
    "invariant_vs_callee_fault": (MAX, "error", OVER),
    "invariant_reversed_arms": (MAX, "error", OVER),
    "invariant_no_callee_fault": (MAX, "invariant", None),
    "order_ab": (0, "invariant", None),
    "order_ba": (0, "invariant", None),
    "enabled_guard_only": (MAX, "ok", None),
    "enabled_guard_reversed": (MAX, "error", OVER),
    "enabled_guard_then_bind": (MAX, "error", OVER),
    "constraint_excluded": (MAX, "error", OVER),
    "constraint_excluded_invariant": (MAX, "error", OVER),
}
CERT = ["enabled_guard_only", "caller_fault_first", "invariant_vs_callee_fault"]


def walks_file(path: Path, ns: list[int]) -> None:
    states = [{"fields": [{"Int": n}]} for n in ns]
    path.write_text(json.dumps({"walks": [{"states": states}]}))


def lean_walks(root: Path, ir: Path, walks: Path, out: Path) -> list[dict]:
    subprocess.run(
        ["lake", "exe", "spockir", "walks", str(ir), str(walks), str(out)],
        cwd=root / "formal" / "SpockIR", check=True,
    )
    return [json.loads(line) for line in out.read_text().splitlines()]


def fault(msg: str) -> str:
    return OVER if msg.startswith(OVER) else ZERO if msg.startswith(ZERO) else msg


def lean_result(work: Path, root: Path, name: str, ir: Path, start: int) -> dict:
    first = work / f"{name}.w1.json"
    walks_file(first, [start])
    answer = lean_walks(root, ir, first, work / f"{name}.o1.jsonl")[1]["answer"]
    if "error" in answer:
        return dict(category="error", identity=fault(answer["error"]["msg"]),
                    trace=[start], emitted=0)
    succs = [s["Struct"][1][0]["Int"] for s in answer["succs"]]
    if succs:
        second = work / f"{name}.w2.json"
        walks_file(second, succs)
        rows = lean_walks(root, ir, second, work / f"{name}.o2.jsonl")[1:]
        # The engine checks each successor's invariants in the order it yields them.
        for i, (n, row) in enumerate(zip(succs, rows, strict=True)):
            if any(v is False for v in row["invariants"]):
                return dict(category="invariant", identity="-", trace=[start, n], emitted=i + 1)
    return dict(category="ok", identity="-", trace=[], emitted=len(succs))


def rust_result(row: list[str]) -> dict:
    kind, detail, generated, trace = row[2], row[4], int(row[6]), row[8]
    # An invariant's trace ends in the violating state; an error's names the state it
    # was exploring. `ok` has no failing trace.
    states = [int(step.rsplit(":", 1)[1]) for step in trace.split()]
    identity = fault(detail.split(": ", 1)[-1]) if kind == "error" else "-"
    return dict(category=kind, identity=identity, trace=states if kind != "ok" else [],
                emitted=generated - 1)


def compare(rust: dict, lean: dict) -> tuple[str, list[str]]:
    diffs = [k for k in ("category", "identity", "trace", "emitted") if rust[k] != lean[k]]
    if "category" in diffs:
        return "OUTCOME", diffs
    return ("DIAGNOSTIC" if diffs else "agree"), diffs


def certification(binary: Path, root: Path, work: Path, here: Path) -> bool:
    bad = False
    print("\ncertification\tcheck exit\tcertificate issued\tspockworld")
    for name in CERT:
        cert = work / f"{name}.cert.json"
        cert.unlink(missing_ok=True)
        run = subprocess.run(
            [binary, "check", "--no-config", "--no-cache", "--workers", "1",
             "--certificate", str(cert), f"{name}.spock"],
            cwd=here / "cert", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        issued = cert.exists()
        world = "-"
        if issued:
            out = work / f"{name}.world.json"
            checked = subprocess.run(
                ["lake", "exe", "spockworld", str(cert), str(out)],
                cwd=root / "formal" / "Cert", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True,
            )
            world = f"exit {checked.returncode}"
            bad |= checked.returncode != 0
        failing = run.returncode != 0
        bad |= issued and failing
        print(f"{name}\t{run.returncode}\t{issued}\t{world}"
              + ("\tISSUED ON A FAILING CHECK" if issued and failing else ""))
    return bad


def main() -> int:
    binary, root, work = (Path(a).resolve() for a in sys.argv[1:4])
    skip = "--no-lean" in sys.argv
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    rows = {line.split("\t")[0].removesuffix(".spock"): line.split("\t")
            for line in (here / "observed.tsv").read_text().splitlines()[1:]}
    if not skip:
        subprocess.run(["lake", "build", "spockir"], cwd=root / "formal" / "SpockIR", check=True)
        subprocess.run(["lake", "build", "spockworld"], cwd=root / "formal" / "Cert", check=True)
    failed = False
    print("fixture\trust\tlean\tdisagreement\tdiffering dimensions\tprediction (info)")
    for name, (start, p_cat, p_id) in PREDICT.items():
        ir = work / f"{name}.ir.json"
        subprocess.run(
            [binary, "check", "--no-config", "--ir-json", str(ir), str(here / f"{name}.spock")],
            check=True,
        )
        if skip:
            walks_file(work / f"{name}.w1.json", [start])
            continue
        rust, lean = rust_result(rows[name]), lean_result(work, root, name, ir, start)
        verdict, diffs = compare(rust, lean)
        failed |= verdict != "agree"
        show = lambda r: f"{r['category']}/{r['identity']} trace={r['trace']} emitted={r['emitted']}"
        pred = f"{p_cat}/{p_id or '-'}" + ("" if (p_cat, p_id or "-") == (lean["category"], lean["identity"]) else " (MISSED)")
        print("\t".join((name, show(rust), show(lean), verdict, ",".join(diffs) or "-", pred)))
    if not skip:
        failed |= certification(binary, root, work, here)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

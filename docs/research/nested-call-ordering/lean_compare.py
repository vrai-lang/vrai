#!/usr/bin/env python3
"""Compare the Lean IR evaluator with the Rust engine on the nested-call fixtures.

usage: lean_compare.py SPOCK_BINARY REPO_ROOT WORKDIR [--no-lean]

For each fixture: export the IR with `spock check --ir-json`, ask the Lean evaluator
(`spockir walks`, formal/SpockIR) for the successors and invariants of the model's start
state, then of each successor it lists, and print them beside the Rust engine's recorded
first problem (observed.tsv). `--no-lean` stops after writing the inputs.

Runs `lake build spockir` in REPO_ROOT/formal/SpockIR: a host-side step for Ops.
Exit 0 when every row matches its prediction, 1 otherwise.
"""
import json
import subprocess
import sys
from pathlib import Path

MAX = 2**63 - 1
OVER, ZERO = "integer overflow", "division by zero"

# The initial state's n, the first failure the IR evaluator is predicted to report (its
# callee is collected whole, so the callee's fault comes first), and where Rust is
# observed to differ from it.
PREDICT = {
    "caller_fault_first": (MAX, ("error", OVER)),
    "reversed_arms": (MAX, ("error", OVER)),
    "no_callee_fault": (MAX, ("error", ZERO)),
    "no_caller_fault": (MAX, ("error", OVER)),
    "invariant_vs_callee_fault": (MAX, ("error", OVER)),
    "invariant_reversed_arms": (MAX, ("error", OVER)),
    "invariant_no_callee_fault": (MAX, ("invariant", "S::positive")),
    "order_ab": (0, ("invariant", "S::small")),
    "order_ba": (0, ("invariant", "S::small")),
}


def walks_file(path: Path, ns: list[int]) -> None:
    states = [{"fields": [{"Int": n}]} for n in ns]
    path.write_text(json.dumps({"walks": [{"states": states}]}))


def lean(root: Path, ir: Path, walks: Path, out: Path) -> list[dict]:
    subprocess.run(
        ["lake", "exe", "spockir", "walks", str(ir), str(walks), str(out)],
        cwd=root / "formal" / "SpockIR", check=True,
    )
    return [json.loads(line) for line in out.read_text().splitlines()]


def value(v: dict) -> int:
    return v["Struct"][1][0]["Int"]


def lean_first(work: Path, root: Path, name: str, ir: Path, start: int) -> tuple:
    first = work / f"{name}.w1.json"
    walks_file(first, [start])
    rows = lean(root, ir, first, work / f"{name}.o1.jsonl")
    answer = rows[1]["answer"]
    if "error" in answer:
        e = answer["error"]
        msg = e["msg"]
        kind = OVER if msg.startswith(OVER) else ZERO if msg.startswith(ZERO) else msg
        return ("error", kind, [], None)
    succs = [value(s) for s in answer["succs"]]
    if not succs:
        return ("ok", "no successors", [], None)
    second = work / f"{name}.w2.json"
    walks_file(second, succs)
    inv = lean(root, ir, second, work / f"{name}.o2.jsonl")[1:]
    # The engine checks each successor's invariants in the order it yields them.
    for n, row in zip(succs, inv, strict=True):
        if False in row["invariants"]:
            return ("invariant", "violated", succs, n)
    return ("ok", "all successors satisfy the invariants", succs, None)


def main() -> int:
    binary, root, work = (Path(a).resolve() for a in sys.argv[1:4])
    skip = "--no-lean" in sys.argv
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    rust = {}
    for line in (here / "observed.tsv").read_text().splitlines()[1:]:
        f = line.split("\t")
        rust[f[0].removesuffix(".spock")] = (f[2], f[4], f[8])
    if not skip:
        subprocess.run(["lake", "build", "spockir"], cwd=root / "formal" / "SpockIR", check=True)
    failed = False
    print("fixture\trust first problem\tlean first problem\tlean successors\tpredicted\tagree")
    for name, (start, predicted) in PREDICT.items():
        ir = work / f"{name}.ir.json"
        subprocess.run(
            [binary, "check", "--no-config", "--ir-json", str(ir), str(here / f"{name}.spock")],
            check=True,
        )
        if skip:
            walks_file(work / f"{name}.w1.json", [start])
            continue
        kind, detail, succs, bad = lean_first(work, root, name, ir, start)
        r_kind, r_detail, r_trace = rust[name]
        r_msg = ZERO if ZERO in r_detail else OVER if OVER in r_detail else r_detail
        ok = kind == predicted[0] and (kind != "error" or detail == predicted[1])
        failed |= not ok
        # Same first problem: the kind, the fault for an error, and for an invariant the
        # state the engine's trace ends in (the first violating successor, in order).
        agree = kind == r_kind and (
            detail == r_msg if kind == "error" else r_trace.endswith(f":{bad}"))
        print("\t".join(map(str, (name, f"{r_kind}: {r_msg} [{r_trace}]", f"{kind}: {detail}",
                                  succs, "yes" if ok else "NO", "yes" if agree else "DISAGREE"))))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

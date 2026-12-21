#!/usr/bin/env python3
"""Compare the Lean IR evaluator with the Rust engine on the nested-call fixtures.

usage: lean_compare.py export SPOCK_BINARY WORKDIR
       lean_compare.py check WORKDIR
       lean_compare.py cert SPOCK_BINARY REPO_ROOT WORKDIR

`export` writes each fixture's IR (`spock check --ir-json`) and WORKDIR/inputs.jsonl. The
Lean step (`just compare`) runs formal/SpockIR/NestedEvents.lean on it into
WORKDIR/lean.jsonl: for `init` and for `next` at each reached state, the ordered outcomes
of the action's program (each yield and each fault, as `SpockIR.outs` lists them), with the
invariants and constraints at each reached state. `check` replays the search over those
events, as any-error/agreement.py does, and compares it with Rust's recorded result
(observed.tsv, from run_rust.py) on four dimensions:

  category   ok / error / invariant (the observable outcome)
  identity   for an error, the fault (overflow or division by zero; a Lean error carries
             no span, so the fault stands for the site, and the fixtures give each site
             its own fault); for an invariant, its name is not compared (one per fixture)
  trace      the states of the failing trace, by their n
  emitted    how many successors were produced up to and including the first problem

A fixture with a difference in category is an OUTCOME disagreement; one that differs only
in identity, trace or emitted is a DIAGNOSTIC disagreement. Exit 1 when any fixture
disagrees on any dimension.

The flat controls (any-error poszx and zx: `any` with no bind) must agree on the events.
`check` also replays every fixture over `collected`, the answer `spockir walks` reports
(`Ctx.successors`: no successors once there is an error), which is what this script read
before. Both controls must disagree with Rust under that reading, or the check fails: it is
the reading that drops the yields before a fault, and the controls show that the events do
not.

`cert` runs `spock check --certificate` on each fixture under cert/ and, if a certificate is
written, `lake exe spockworld CERT OUT` (formal/Cert, after `lake build spockworld`). Exit 1
when a certificate is issued for a failing check or refused by `spockworld`.
"""
import json
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

OVER, ZERO = "integer overflow", "division by zero"
HERE = Path(__file__).resolve().parent

# The fixtures, with the Lean outcome predicted from collect/stepD (information only).
PREDICT = {
    "caller_fault_first": ("error", OVER),
    "reversed_arms": ("error", OVER),
    "no_callee_fault": ("error", ZERO),
    "no_caller_fault": ("error", OVER),
    "invariant_vs_callee_fault": ("error", OVER),
    "invariant_reversed_arms": ("error", OVER),
    "invariant_no_callee_fault": ("invariant", None),
    "order_ab": ("invariant", None),
    "order_ba": ("invariant", None),
    "enabled_guard_only": ("ok", None),
    "enabled_guard_reversed": ("error", OVER),
    "enabled_guard_then_bind": ("error", OVER),
    "constraint_excluded": ("error", OVER),
    "constraint_excluded_invariant": ("error", OVER),
}
# Flat `any` controls from any-error: no bind, so the events and Rust agree.
CONTROLS = {"poszx": ("invariant", None), "zx": ("error", OVER)}
CERT = ["enabled_guard_only", "caller_fault_first", "invariant_vs_callee_fault"]


class Result(NamedTuple):
    category: str
    identity: str
    trace: list[int]
    emitted: int


class Difference(Exception):
    pass


def spec(name: str) -> Path:
    return HERE.parent / "any-error" / f"{name}.spock" if name in CONTROLS else HERE / f"{name}.spock"


def fault(msg: str) -> str:
    return OVER if msg.startswith(OVER) else ZERO if msg.startswith(ZERO) else msg


def identity(err: dict) -> str:
    # An `undefined` error is a fault the model reached; anything else (a budget, an
    # unsupported construct) is kept whole, so it cannot pass for one.
    return fault(err["msg"]) if err["kind"] == "undefined" else f"{err['kind']}: {err['msg']}"


def as_events(obs: dict, reading: str) -> list:
    if reading == "events":
        return obs["events"]
    collected = obs["collected"]
    return [collected] if isinstance(collected, dict) else collected


def replay(doc: dict, reading: str = "events") -> Result:
    """The engine's search over Lean's outcomes: breadth first, each state's outcomes in
    order, the invariants then the constraints on every yielded state (search checks an
    invariant even on an excluded successor), the first fault or violation is the answer."""
    if "load" in doc:
        return Result("error", identity(doc["load"]), [], 0)
    rows = {r["n"]: r for r in doc["rows"]}
    parent: dict[int, int | None] = {}
    pending: list[int | None] = [None]
    emitted = 0

    def path(n: int | None) -> list[int]:
        out = []
        while n is not None:
            out.append(n)
            n = parent[n]
        return out[::-1]

    while pending:
        origin = pending.pop(0)
        if origin is None:
            obs = doc["init"]
        elif origin in rows:
            obs = rows[origin]["step"]
        else:
            raise Difference(f"state {origin} is past the probe's bound")
        for event in as_events(obs, reading):
            if isinstance(event, dict):
                return Result("error", identity(event), path(origin), emitted)
            if origin is not None:
                emitted += 1
            if event not in rows:
                raise Difference(f"state {event} is past the probe's bound")
            row = rows[event]
            # The invariants first, then the constraints, as agreement.py orders them.
            for checks in (row["invariants"], row["constraints"]):
                for err in (v for v in checks if isinstance(v, dict)):
                    return Result("error", identity(err), path(origin), emitted)
                if checks is row["invariants"] and False in checks:
                    return Result("invariant", "-", path(origin) + [event], emitted)
            if False not in row["constraints"] and event not in parent:
                parent[event] = origin
                pending.append(event)
    return Result("ok", "-", [], emitted)


def rust_result(row: list[str]) -> Result:
    kind, detail, generated, trace = row[2], row[4], int(row[6]), row[8]
    # An invariant's trace ends in the violating state; an error's names the state it
    # was exploring. `ok` has no failing trace.
    states = [int(step.rsplit(":", 1)[1]) for step in trace.split()]
    ident = fault(detail.split(": ", 1)[-1]) if kind == "error" else "-"
    return Result(kind, ident, states if kind != "ok" else [], generated - 1)


def compare(rust: Result, lean: Result) -> tuple[str, list[str]]:
    diffs = [k for k in Result._fields if getattr(rust, k) != getattr(lean, k)]
    if "category" in diffs:
        return "OUTCOME", diffs
    return ("DIAGNOSTIC" if diffs else "agree"), diffs


def show(r: Result) -> str:
    return f"{r.category}/{r.identity} trace={r.trace} emitted={r.emitted}"


def export(binary: Path, work: Path) -> None:
    work.mkdir(parents=True, exist_ok=True)
    with (work / "inputs.jsonl").open("w") as out:
        for name in [*PREDICT, *CONTROLS]:
            ir = work / f"{name}.ir.json"
            subprocess.run([binary, "check", "--no-config", "--ir-json", ir, spec(name)],
                           check=True, stdout=subprocess.DEVNULL)
            print(json.dumps(dict(name=name, ir=json.loads(ir.read_text()))), file=out)


def check(work: Path) -> int:
    rows = {Path(line.split("\t")[0]).stem: line.split("\t")
            for line in (HERE / "observed.tsv").read_text().splitlines()[1:]}
    lean = {d["name"]: d["lean"] for d in map(json.loads, (work / "lean.jsonl").read_text().splitlines())}
    expected = {**PREDICT, **CONTROLS}
    if sorted(lean) != sorted(expected) or sorted(rows) != sorted(expected):
        raise Difference(f"inventory: lean {sorted(lean)}, observed {sorted(rows)}")
    failed = False
    split = {}
    print("fixture\trust\tlean (events)\tdisagreement\tdiffering dimensions"
          "\twalks reading (collected)\tprediction (info)")
    for name, (p_cat, p_id) in expected.items():
        rust, got = rust_result(rows[name]), replay(lean[name])
        verdict, diffs = compare(rust, got)
        old, old_diffs = compare(rust, replay(lean[name], "collected"))
        split[name] = old
        failed |= verdict != "agree"
        pred = f"{p_cat}/{p_id or '-'}" + ("" if (p_cat, p_id or "-") == got[:2] else " (MISSED)")
        print("\t".join((name + (" (control)" if name in CONTROLS else ""), show(rust), show(got),
                         verdict, ",".join(diffs) or "-",
                         f"{old} {','.join(old_diffs) or '-'}", pred)))
    for name in CONTROLS:
        if compare(rust_result(rows[name]), replay(lean[name]))[0] != "agree":
            raise Difference(f"control {name} disagrees on the ordered events")
        if split[name] == "agree":
            raise Difference(f"control {name} agrees under the walks reading: the check is vacuous")
    agree = sum(compare(rust_result(rows[n]), replay(lean[n]))[0] == "agree" for n in PREDICT)
    print(f"\n{agree} of {len(PREDICT)} fixtures agree on the ordered events; "
          f"both controls agree on the events and split under the walks reading.")
    return 1 if failed else 0


def certification(binary: Path, root: Path, work: Path) -> int:
    bad = False
    print("certification\tcheck exit\tcertificate issued\tspockworld")
    for name in CERT:
        cert = work / f"{name}.cert.json"
        cert.unlink(missing_ok=True)
        run = subprocess.run(
            [binary, "check", "--no-config", "--no-cache", "--workers", "1",
             "--certificate", str(cert), f"{name}.spock"],
            cwd=HERE / "cert", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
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
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    match argv:
        case ["export", binary, work]:
            export(Path(binary).resolve(), Path(work).resolve())
            return 0
        case ["check", work]:
            return check(Path(work).resolve())
        case ["cert", binary, root, work]:
            return certification(*(Path(a).resolve() for a in (binary, root, work)))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

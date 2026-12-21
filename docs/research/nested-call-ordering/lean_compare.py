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

The flat controls (any-error poszx and zx: `any` with no bind) pin Lean's documents: `init`
yields MAX alone, `next` at MAX has the ordered events `[0, overflow]` and collects the
overflow, and the replay agrees with Rust. `check` also replays every fixture over
`collected`, the answer `spockir walks` reports (`Ctx.successors`: no successors once there
is an error), which is what this script read before. Under that reading zx must disagree on
`emitted` alone and poszx on every dimension. Otherwise the check fails: that reading drops
the yields before a fault, and the controls show the events keep them. A fixture, observed
row or state given twice is refused.

`cert` runs `spock check --certificate` on each fixture under cert/ and requires its
expected result (CERT_EXPECT): enabled_guard_only exits 0 with a certificate that
`lake exe spockworld CERT OUT` accepts (formal/Cert, after `lake build spockworld`);
caller_fault_first exits 150 and invariant_vs_callee_fault 12, neither with a certificate.
Exit 1 on any other result, including a spockworld that cannot be run.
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
# The ordered events at MAX and the walks-reading disagreement each control must show.
CONTROL_EVENTS = [0, OVER]
CONTROL_SPLIT = {"zx": ("DIAGNOSTIC", ["emitted"]),
                 "poszx": ("OUTCOME", ["category", "identity", "trace", "emitted"])}
# Exit code and whether a certificate must be issued (and accepted by spockworld).
CERT_EXPECT = {"enabled_guard_only": (0, True), "caller_fault_first": (150, False),
               "invariant_vs_callee_fault": (12, False)}
CERT = list(CERT_EXPECT)
MAX = 2**63 - 1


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
    rows = unique((r["n"], r) for r in doc["rows"])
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


def unique(pairs, what: str = "state") -> dict:
    out = {}
    for key, value in pairs:
        if key in out:
            raise Difference(f"{what} {key} given twice")
        out[key] = value
    return out


def normalized(events: list) -> list:
    return [e if type(e) is int else identity(e) if isinstance(e, dict) else repr(e)
            for e in events]


def check_control(name: str, rust: Result, doc: dict) -> None:
    if "load" in doc:
        raise Difference(f"control {name} did not load: {doc['load']}")
    rows = unique((r["n"], r) for r in doc["rows"])
    init, at_max = doc["init"], rows.get(MAX)
    for field in ("events", "collected"):
        got = init[field]
        if not (isinstance(got, list) and [type(v) for v in got] == [int] and got == [MAX]):
            raise Difference(f"control {name}: init {field} must be [MAX] alone, got {got!r}")
    if at_max is None:
        raise Difference(f"control {name}: no row for MAX")
    events, collected = normalized(at_max["step"]["events"]), at_max["step"]["collected"]
    if events != CONTROL_EVENTS:
        raise Difference(f"control {name}: events at MAX {events}, expected {CONTROL_EVENTS}")
    if not isinstance(collected, dict) or identity(collected) != OVER:
        raise Difference(f"control {name}: collected {collected!r}, expected the overflow")
    if compare(rust, replay(doc))[0] != "agree":
        raise Difference(f"control {name} disagrees on the ordered events")
    split = compare(rust, replay(doc, "collected"))
    if split != CONTROL_SPLIT[name]:
        raise Difference(f"control {name}: walks reading gives {split}, "
                         f"expected {CONTROL_SPLIT[name]}")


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


def check(work: Path, observed: Path = HERE / "observed.tsv") -> int:
    rows = unique(((Path(line.split("\t")[0]).stem, line.split("\t"))
                   for line in observed.read_text().splitlines()[1:]), "observed row")
    lean = unique(((d["name"], d["lean"]) for d in
                   map(json.loads, (work / "lean.jsonl").read_text().splitlines())), "fixture")
    expected = {**PREDICT, **CONTROLS}
    if sorted(lean) != sorted(expected) or sorted(rows) != sorted(expected):
        raise Difference(f"inventory: lean {sorted(lean)}, observed {sorted(rows)}")
    for name in CONTROLS:
        check_control(name, rust_result(rows[name]), lean[name])
    failed = False
    print("fixture\trust\tlean (events)\tdisagreement\tdiffering dimensions"
          "\twalks reading (collected)\tprediction (info)")
    for name, (p_cat, p_id) in expected.items():
        rust, got = rust_result(rows[name]), replay(lean[name])
        verdict, diffs = compare(rust, got)
        old, old_diffs = compare(rust, replay(lean[name], "collected"))
        failed |= verdict != "agree"
        pred = f"{p_cat}/{p_id or '-'}" + ("" if (p_cat, p_id or "-") == got[:2] else " (MISSED)")
        print("\t".join((name + (" (control)" if name in CONTROLS else ""), show(rust), show(got),
                         verdict, ",".join(diffs) or "-",
                         f"{old} {','.join(old_diffs) or '-'}", pred)))
    agree = sum(compare(rust_result(rows[n]), replay(lean[n]))[0] == "agree" for n in PREDICT)
    print(f"\n{agree} of {len(PREDICT)} fixtures agree on the ordered events; "
          f"both controls show [0, overflow], agree on it and split as expected under the walks reading.")
    return 1 if failed else 0


def certification(binary: Path, root: Path, work: Path,
                  world: list[str] | None = None) -> int:
    """Each probe fixture's expected exit and issuance; an issued certificate must be accepted
    by spockworld (`world`, run from formal/Cert; `lake exe spockworld` by default)."""
    world = world or ["lake", "exe", "spockworld"]
    bad = False
    print("certification\tcheck exit\tcertificate issued\tspockworld\tverdict")
    for name, (exit_code, issue) in CERT_EXPECT.items():
        cert = work / f"{name}.cert.json"
        cert.unlink(missing_ok=True)
        try:
            run = subprocess.run(
                [binary, "check", "--no-config", "--no-cache", "--workers", "1",
                 "--certificate", str(cert), f"{name}.spock"],
                cwd=HERE / "cert", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            code = run.returncode
        except OSError as exc:
            code = f"not run ({exc.strerror})"
        issued = cert.exists()
        problems = []
        if code != exit_code:
            problems.append(f"expected exit {exit_code}")
        if issued != issue:
            problems.append("expected a certificate" if issue else "ISSUED ON A FAILING CHECK")
        accepted = "-"
        if issued:
            try:
                checked = subprocess.run(
                    [*world, str(cert), str(work / f"{name}.world.json")],
                    cwd=root / "formal" / "Cert", stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, text=True,
                )
                accepted = f"exit {checked.returncode}"
                if checked.returncode != 0:
                    problems.append("spockworld refused it")
            except OSError as exc:
                accepted = f"not run ({exc.strerror})"
                problems.append("spockworld could not run")
        bad |= bool(problems)
        print(f"{name}\t{code}\t{issued}\t{accepted}\t{'; '.join(problems) or 'as expected'}")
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
    print(__doc__ or "usage: lean_compare.py export|check|cert ...", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

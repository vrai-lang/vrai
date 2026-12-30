"""Experimental F0030 past.fair evidence. No registration or coverage credit.

Keep the original collection pins independently. Installed request hashes include
the engine's elapsed seconds. Compare those hashes with the recorded audit log
and compare the decisions with new checks that never consume saved answers.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
sys.path[:0] = [str(ROOT / "formal/experimental/f0/frontend/cli"), str(ROOT / "ci/language_coverage")]
from test_fair_past import CERT, FLAG, HISTORY, check, invoke
from grade_evidence import exact, invalid_number, unique
from inventory import require

SOURCE = "458bc258e1d08f9e7cc6b755fdc7b11665a1291c37f2aef570cdf3a39c82358c"
MODELS = ("history_ok", "history_bad")
DEFAULT = ["--local", "--no-config", "--no-cache"]
FLAGS = dict(default=DEFAULT, ordinary=[FLAG, "--local", "--no-config", "--workers", "1", "--no-cache"],
             installed=[FLAG, CERT])
PROFILE = ["experimental-ghost-carriers"]
STATEMENT = "FairPastStatementV11.Claim"
PROPERTY = "State::ordered"


def read(raw: bytes) -> dict:
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid_number)


def inputs(revision: str, binary: Path, dump: Path) -> dict:
    git = ["git", "--no-replace-objects"]
    require(re.fullmatch("[0-9a-f]{40}", revision)
            and subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip() == revision,
            "expected the full checkout revision")
    subprocess.run([*git, "diff", "--no-ext-diff", "--quiet", "HEAD", "--"], check=True)
    require(check.digest(HISTORY) == SOURCE, "changed history fixture")
    graph = read(subprocess.check_output([dump, HISTORY]))
    exact([graph["entry"], [f["path"] for f in graph["files"]], graph["lowered"]],
          [str(HISTORY), [str(HISTORY)], dict.fromkeys(MODELS)], "source, imports or lowering drift")
    tools = {p.name: check.digest(p) for p in (binary, dump, check.compiler())}
    return dict(diagnostic="past.fair", revision=revision, source=str(HISTORY), sha256=SOURCE,
                imports={}, tools=tools, profile=PROFILE, flags=FLAGS)


def checked_side(model: str, side: dict) -> str:
    bad = model == "history_bad"
    code, status = (1, "refuted") if bad else (0, "verified-full")
    default, ordinary, installed = (side[k]["report"] for k in FLAGS)
    exact([side[k]["exit"] for k in FLAGS], [150, code, code], f"{model}: exits")
    exact([default["model"], default["spec"], default["outcome"]["kind"]],
          [model, str(HISTORY), "error"], "expected default refusal")
    require("fair extensions" in default["outcome"]["message"], "unrelated default refusal")

    result = installed["result"]
    receipt = result["receipt"]
    engine = result["ordinary"]
    exact(installed, dict(model=model, experimental=True, unsigned=True, profile=PROFILE,
                          result=dict(status=status, engine="finite", semantics="v1.1",
                                      ordinary=engine, receipt=receipt)), "installed verdict")
    outcome = dict(kind="property", name=PROPERTY) if bad else dict(kind="ok")
    states = [{"n": 0}, {"n": 2}] if bad else []
    for report in (ordinary, engine):
        exact([report["version"], report["spec"], report["model"], report["outcome"],
               report["unchecked"], [s["state"] for s in report["trace"]],
               report.get("back_to"), report.get("back_step"), report.get("trace_kind")],
              [1, str(HISTORY), model, outcome, [], states, None, None, None], "ordinary decision")
    exact(ordinary["trace"], engine["trace"], "changed original trace")

    request = receipt["request"]
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request)
            and request != "0" * 64, "malformed request")
    # The derived model replaces fairness in slot 2 and inherits property 3.
    clause = dict(position=2, index=0)
    duties = dict(name=PROPERTY, property=dict(position=3, index=0), written=[clause],
                  instances=[dict(clause=clause, strong=False, names=[], values=[])],
                  invariants=[], steps=None, refinements=[])
    expected = dict(model=model, request=request, status=status, statement=STATEMENT, duties=duties)
    if bad:
        # The fair extension can stutter forever at the cut (back = null).
        loop = receipt["lasso"]
        tail, back = loop["states"], loop["back"]
        require(isinstance(tail, list) and len(tail) >= len(states), "missing fair extension")
        exact(tail, states + [{"n": 2}] * (len(tail) - 2), "wrong fair extension")
        require(back is None or type(back) is int and 1 <= back < len(tail) - 1, "invalid loop edge")
        expected.update(prefix=states, at=1, lasso=dict(states=tail, back=back))
    exact(receipt, expected, "wrong audited claim")
    exact(side["attempt"], dict(model=model, route="fair-past", request=request, status=status,
                                statement=STATEMENT, proposal=1, replay=2, audit=1), "wrong audit log")
    return request


def run_side(binary: Path, model: str, log: Path) -> dict:
    code = 1 if model == "history_bad" else 0
    default = invoke(binary, HISTORY, model, 150, *FLAGS["default"])
    ordinary = invoke(binary, HISTORY, model, code, *FLAGS["ordinary"])
    run = subprocess.run([binary, "check", HISTORY, "--model", model, "--json", *FLAGS["installed"]],
                         env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)),
                         stdout=subprocess.PIPE, timeout=1800)
    require(run.returncode == code, (model, run.returncode, run.stdout[:1200]))
    row, = map(read, log.read_bytes().splitlines())
    attempt = {k: row[k] for k in ("model", "route", "request", "status", "statement")}
    for stage in ("proposal", "replay", "audit"):
        attempt[stage] = row[stage]["processes"]
    side = dict(default=dict(exit=150, report=default), ordinary=dict(exit=code, report=ordinary),
                installed=dict(exit=run.returncode, report=read(run.stdout)), attempt=attempt)
    request = checked_side(model, side)
    print(model, "default 150, ordinary and installed", code, request, file=sys.stderr, flush=True)
    return side


def collect(revision: str) -> dict:
    meta = subprocess.check_output(["cargo", "+1.100.1", "metadata", "--locked", "--no-deps",
                                    "--format-version", "1"], cwd="spock")
    debug = Path(json.loads(meta)["target_directory"]) / "debug"
    binary, dump = debug / "spock", debug / "examples/surface_ast_dump"
    packet = inputs(revision, binary, dump)
    with TemporaryDirectory() as tmp:
        sides = {m: run_side(binary, m, Path(tmp) / m) for m in MODELS}
    exact(inputs(revision, binary, dump), packet, "input drift during collection")
    return dict(packet, sides=sides)


def decisions(packet: dict) -> tuple[dict, dict]:
    """Separate the per-run fields only after checking each request against its own audit."""
    stable = deepcopy(packet)
    sides = stable["sides"]
    require(sides.keys() == set(MODELS), "expected both history models")
    requests = {}
    for model, side in sides.items():
        requests[model] = checked_side(model, side)
        result = side["installed"]["report"]["result"]
        del result["receipt"]["request"], side["attempt"]["request"]
        for report in (side["default"]["report"], side["ordinary"]["report"], result["ordinary"]):
            seconds = report.pop("seconds")
            require(type(seconds) is float and math.isfinite(seconds) and seconds >= 0, "invalid duration")
    require(len(set(requests.values())) == 2, "duplicate requests")
    return stable, requests


def verify(raw: bytes, pins: dict, fresh: dict) -> None:
    try:
        expected, _ = decisions(fresh)
        saved, requests = decisions(read(raw))
        exact(saved, expected, "past.fair differs from fresh checks")
        exact(pins, dict(revision=fresh["revision"], sha256=sha256(raw).hexdigest(),
                         tools=fresh["tools"], requests=requests), "collection pins differ")
    except (KeyError, IndexError, TypeError, AttributeError) as error:
        raise ValueError("malformed past.fair evidence") from error


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("pins", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        raw, pins = args.verify.read_bytes(), read(args.pins.read_bytes())
        verify(raw, pins, collect(args.revision))
        print("Verified past.fair against fresh results at", args.revision)
    else:
        packet = collect(args.revision)
        _, requests = decisions(packet)
        raw = (json.dumps(packet, allow_nan=False, separators=(",", ":")) + "\n").encode()
        pins = dict(revision=args.revision, sha256=sha256(raw).hexdigest(),
                    tools=packet["tools"], requests=requests)
        with args.pins.open("x") as stream:
            print(json.dumps(pins, allow_nan=False), file=stream)
        sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()

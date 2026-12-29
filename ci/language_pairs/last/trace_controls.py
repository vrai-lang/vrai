"""Experimental declaration checks. The expected bindings never enter either checker."""
import csv
import json
import os
from pathlib import Path
import tempfile

import check
from exercise import CONSENT_REQUIRED, Exercise, SLOT
from inventory import require
from cases import BIN, DUMPS
from probe import HERE, check as check_pair, probe
from validate import CORPUS

ENTRY = str(HERE / "trace_controls.spock")


def listing(position: int, *names: str) -> dict:
    return dict(position=position, names=list(names))


def declarations(send: str, reset: str, line: str, *, hidden: dict | None = None,
                 inputs: dict | None = None, environment: dict | None = None,
                 log: dict | None = None) -> dict:
    return dict(evidence="declaration only", hidden=hidden, inputs=inputs, environment=environment,
                log=log, owners=[["State::send", send], ["State::reset", reset], ["State::line", line]])


HIDDEN = listing(4, "send")
RESET = listing(5, "reset")
# Both deltas must carry the same declaration, including inherited positions.
PAIRS = [
    ("hidden", "hidden_ok", "hidden_bad",
     declarations("environment", "test", "test", hidden=HIDDEN)),
    ("inputs", "inputs_ok", "inputs_bad",
     declarations("test", "system", "system", inputs=listing(4, "send"))),
    ("inputs", "inputs_none", "inputs_none_bad",
     declarations("system", "system", "system", inputs=listing(4))),
    ("environment", "environment_ok", "environment_bad",
     declarations("environment", "test", "system", hidden=HIDDEN, inputs=RESET, environment=listing(6, "send"))),
    ("environment", "environment_none", "environment_none_bad",
     declarations("system", "test", "system", hidden=HIDDEN, inputs=RESET, environment=listing(6))),
    ("environment", "environment_default", "environment_default_bad",
     declarations("environment", "test", "system", hidden=HIDDEN, inputs=RESET)),
    ("log", "log_ok", "log_bad", declarations("test", "test", "test", log=listing(4, "line"))),
    ("log", "decoder_swap", "decoder_violation", declarations("test", "test", "test", log=listing(4, "reverse"))),
]
ORDERED = [
    ("inputs", "ordered_inputs", declarations("test", "test", "system", inputs=listing(4, "reset", "send"))),
    ("environment", "ordered_environment", declarations("environment", "environment", "system",
        hidden=listing(4, "send", "reset"), inputs=listing(5), environment=listing(6, "reset", "send"))),
]
REFUSALS = {
    "invalid_owner": "environment says whose hidden steps are the environment's, and needs inputs: `inputs = [State::submit]`",
    "hidden_input": "State::send is hidden",
    "visible_environment": "State::line isn't hidden",
    "duplicate_inputs": "inputs lists State::send twice",
    "duplicate_environment": "environment lists State::send twice",
    "outside_next": "next never takes a step of State::reverse",
    "decoder_init": "State::init is the model's init",
    "decoder_next": "State::next is the model's next",
    "decoder_no_line": "State::send must take `self` and one line, and return the state",
    "decoder_wrong_result": "State::flag must take `self` and one line, and return the state",
    "decoder_predicate": "State::small isn't an action",
    "decoder_fork": "State::fork calls State::reset on another state",
}


def accepted(log: Path, row: dict, model: str, expected: dict, bad: bool) -> None:
    data = probe(ENTRY, model, log)
    require(not data["experimental"][2], (model, data["experimental"][2]))
    check_pair(row, data, bad)
    stock = data["ordinary"][1]
    result = data["experimental"][1]["result"]
    require(result["status"] == ("refuted" if bad else "verified-full")
            and result["receipt"]["statement"] == "SourceStatementV11.Claim"
            and result["trace"] == result["receipt"]["trace"] == expected, (model, result))
    if bad:
        require([step["state"] for step in stock["trace"]] == [dict(n=0), dict(n=2)]
                and stock["trace"][1]["action"] == "State::send", (model, stock))
        require(result["states"] == 2 and result["failure"] == SLOT
                and not any(result["scope"].values()), (model, result))
    else:
        require(stock["distinct"] == 2 and not stock["trace"], (model, stock))


def refused(exercise: Exercise, graph: dict, log: Path, model: str, reason: str) -> None:
    data = probe(ENTRY, model, log)
    code, stock, _ = data["ordinary"]
    exit_code, answer, diagnostic = data["experimental"]
    result = answer["result"]
    print(model, code, exit_code, result, flush=True)
    CORPUS["shaped"](result)
    message = stock["outcome"]["message"]
    require(code == 150 and stock["model"] == model and stock["outcome"]["kind"] == "error"
            and message.startswith(reason) and data["lower"] == [message, message], data)
    require(not diagnostic and answer["model"] == model and exit_code == 15
            and result["status"] == "unverified" and result["reason"] == "engine refused: " + message, data)
    # With Rust lowering out of the way, Lean must still withhold the declaration.
    behind = exercise.finite(dict(graph=graph, model=model, consent=False, limit=100))
    require(behind["status"] == "unverified" and behind["reason"].startswith(CONSENT_REQUIRED), (model, behind))


def stale(exercise: Exercise, model: str, key: str, old: dict) -> None:
    # Start with an audited proof. Change only the declaration in its packet.
    job, _ = exercise.full_job(model, ENTRY, model)
    path = job / "packet.json"
    packet = json.loads(path.read_bytes())
    require(packet["trace"][key] != old, (model, old))
    packet["trace"][key] = old
    path.write_text(json.dumps(packet))
    exercise.rejected(model, "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
    audit = (job / "Audit.log").read_text()
    require("evidence drift" in audit, audit)


def main(home: Path) -> None:
    exercise = Exercise(Path(BIN).resolve(), Path(DUMPS[1]).resolve(), home)
    # Keep first-build linker diagnostics separate from the CLI's stderr.
    for name in check.DISCOVERY:
        check.writer(exercise.lean, exercise.lib, name)
    log = home / "attempts.jsonl"
    os.environ["SPOCK_SOURCE_COSTS"] = str(log)
    with (HERE / "pairs.tsv").open() as stream:
        rows = {r["model"]: r for r in csv.DictReader(stream, delimiter="\t") if r["file"] == "trace"}
    for key, good, bad, expected in PAIRS:
        accepted(log, rows[key], good, expected, False)
        accepted(log, rows[key], bad, expected, True)
    for key, model, expected in ORDERED:
        accepted(log, rows[key], model, expected, False)
    graph = exercise.graph(ENTRY)
    for model, reason in REFUSALS.items():
        refused(exercise, graph, log, model, reason)
    stale(exercise, "decoder_swap", "log", listing(4, "line"))
    stale(exercise, "ordered_inputs", "inputs", listing(4, "send", "reset"))
    stale(exercise, "ordered_environment", "environment", listing(6, "send", "reset"))
    print(f"passed {len(PAIRS)} safety pairs, {len(ORDERED)} ordered lists, {len(REFUSALS)} refusals, 3 stale packets")


if __name__ == "__main__":
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["HOME"] = tmp
        main(Path(tmp))

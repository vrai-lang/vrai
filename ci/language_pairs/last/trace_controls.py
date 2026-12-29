"""Experimental declaration checks. The expected bindings never enter either checker."""
import csv
import json
import os
from pathlib import Path
import tempfile

import check
from exercise import CONSENT_REQUIRED, Exercise
from inventory import require
from cases import BIN, DUMPS
from decl_evidence import ENTRY, DeclarationResult, validate_declarations
from expansion import files
from probe import HERE, check as check_pair, probe
from run import digest
from validate import CORPUS


def listing(position: int, *names: str) -> dict:
    return dict(position=position, names=list(names))


# Keep the probe order independent of the validator's grouping by setting.
PAIRS = [
    ("hidden", "hidden_ok", "hidden_bad"),
    ("inputs", "inputs_ok", "inputs_bad"),
    ("inputs", "inputs_none", "inputs_none_bad"),
    ("environment", "environment_ok", "environment_bad"),
    ("environment", "environment_none", "environment_none_bad"),
    ("environment", "environment_default", "environment_default_bad"),
    ("log", "log_ok", "log_bad"),
    ("log", "decoder_swap", "decoder_violation"),
]
ORDERED = [("inputs", "ordered_inputs"), ("environment", "ordered_environment")]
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


def accepted(log: Path, row: dict, model: str, bad: bool) -> dict:
    data = probe(ENTRY, model, log)
    check_pair(row, data, bad)
    code, stock, _ = data["ordinary"]
    if not bad:
        require(stock["distinct"] == 2, (model, stock))

    # Match run.collect without rerunning the checker or deriving attempts from receipts.
    entry = data["entry"]
    ordinary = {k: stock[k] for k in ("outcome", "unchecked", "trace", "back_to") if k in stock}
    attempts = [{k: a[k] for k in ("model", "request", "status", "statement", "reason", "route")}
                | {k: a[k]["processes"] for k in ("audit", "replay")} for a in data["attempts"]]
    return dict(command=[BIN, "check", entry, "--model", data["model"]],
                files={path: digest(path) for path in files(entry)}, lowered=data["lower"],
                stock=[code, ordinary], answer=data["experimental"][:2], attempts=attempts)


def declaration_rows(log: Path) -> tuple[DeclarationResult, ...]:
    with (HERE / "pairs.tsv").open() as stream:
        rows = {r["model"]: r for r in csv.DictReader(stream, delimiter="\t") if r["file"] == "trace"}
    cases = {}
    for key, good, bad in PAIRS:
        cases[good] = accepted(log, rows[key], good, False)
        cases[bad] = accepted(log, rows[key], bad, True)
    for key, model in ORDERED:
        cases[model] = accepted(log, rows[key], model, False)
    return validate_declarations(cases)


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
    rows = declaration_rows(log)
    graph = exercise.graph(ENTRY)
    for model, reason in REFUSALS.items():
        refused(exercise, graph, log, model, reason)
    stale(exercise, "decoder_swap", "log", listing(4, "line"))
    stale(exercise, "ordered_inputs", "inputs", listing(4, "send", "reset"))
    stale(exercise, "ordered_environment", "environment", listing(6, "send", "reset"))
    for row in rows:
        print(row.setting, row.evidence, row.requests)
    print(f"passed {len(PAIRS)} safety pairs, {len(ORDERED)} ordered lists, {len(REFUSALS)} refusals, 3 stale packets")


if __name__ == "__main__":
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["HOME"] = tmp
        main(Path(tmp))

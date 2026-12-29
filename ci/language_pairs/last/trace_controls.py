"""Experimental declaration checks. The expected bindings never enter either checker.

Set TRACE_CONTROLS_JSON to the full source commit when running just trace-controls
to emit one diagnostic packet on stdout. Each collection has its own run ID.
"""
from contextlib import nullcontext, redirect_stdout
import csv
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import uuid

import check
from exercise import CONSENT_REQUIRED, Exercise
from inventory import require
from cases import BIN, DUMPS, FLAGS
from decl_evidence import ENTRY, DeclarationResult, validate_declarations
from expansion import files
from probe import HERE, check as check_pair, probe
from run import digest
from validate import CORPUS, observation, unique

ORDINARY = ["--json", "--no-cache"]
ATTEMPT_FIELDS = ("model", "request", "status", "statement", "reason", "route")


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
    attempts = [{k: a[k] for k in ATTEMPT_FIELDS}
                | {k: a[k]["processes"] for k in ("audit", "replay")} for a in data["attempts"]]
    return dict(command=[BIN, "check", entry, "--model", data["model"]],
                files={path: digest(path) for path in files(entry)}, lowered=data["lower"],
                stock=[code, ordinary], answer=data["experimental"][:2], attempts=attempts)


def declaration_cases(log: Path) -> dict:
    with (HERE / "pairs.tsv").open() as stream:
        rows = {r["model"]: r for r in csv.DictReader(stream, delimiter="\t") if r["file"] == "trace"}
    cases = {}
    for key, good, bad in PAIRS:
        cases[good] = accepted(log, rows[key], good, False)
        cases[bad] = accepted(log, rows[key], bad, True)
    for key, model in ORDERED:
        cases[model] = accepted(log, rows[key], model, False)
    return cases


def declaration_rows(cases: dict) -> tuple[DeclarationResult, ...]:
    rows = validate_declarations(cases)
    for model, case in cases.items():
        require(case.keys() == {"command", "files", "lowered", "stock", "answer", "attempts"}, "wrong case")
        for attempt in case["attempts"]:
            require(attempt.keys() == {*ATTEMPT_FIELDS, "audit", "replay"}
                    and all(isinstance(attempt[k], str) for k in ATTEMPT_FIELDS)
                    and all(type(attempt[k]) is int and attempt[k] >= 0 for k in ("audit", "replay")),
                    "malformed attempt")
        observation(case, ENTRY, model)
    return rows


def groups(rows: tuple[DeclarationResult, ...]) -> dict:
    return {row.setting.removeprefix("setting."): dict(evidence=row.evidence, requests=dict(row.requests))
            for row in rows}


def tool_digests(lean: Path) -> dict[str, str]:
    return {tool: digest(tool) for tool in [BIN, *DUMPS]} | {"lean": digest(lean)}


def validate_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    """Recheck a saved diagnostic against independent provenance and checkout sources."""
    packet = json.loads(text, object_pairs_hook=unique)
    require(packet.keys() == {"diagnostic", "revision", "run", "tools", "profiles", "flags", "ordinary",
                              "cases", "groups"} and packet["diagnostic"] == "trace-controls", "wrong diagnostic")
    require(re.fullmatch("[0-9a-f]{40}", revision) and packet["revision"] == revision
            and re.fullmatch("[0-9a-f]{32}", packet["run"]), "wrong revision or run")
    require(packet["tools"] == tools and tools.keys() == {BIN, *DUMPS, "lean"}
            and all(re.fullmatch("[0-9a-f]{64}", h) for h in tools.values()), "wrong tool digests")
    require(packet["profiles"] == DUMPS and packet["flags"] == FLAGS and packet["ordinary"] == ORDINARY,
            "wrong profile or command flags")
    require(packet["groups"] == groups(declaration_rows(packet["cases"])), "wrong declaration groups")
    return packet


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


def controls(exercise: Exercise, log: Path) -> tuple[dict, tuple[DeclarationResult, ...]]:
    # Keep first-build linker diagnostics separate from the CLI's stderr.
    for name in check.DISCOVERY:
        check.writer(exercise.lean, exercise.lib, name)
    os.environ["SPOCK_SOURCE_COSTS"] = str(log)
    cases = declaration_cases(log)
    rows = declaration_rows(cases)
    graph = exercise.graph(ENTRY)
    for model, reason in REFUSALS.items():
        refused(exercise, graph, log, model, reason)
    stale(exercise, "decoder_swap", "log", listing(4, "line"))
    stale(exercise, "ordered_inputs", "inputs", listing(4, "send", "reset"))
    stale(exercise, "ordered_environment", "environment", listing(6, "send", "reset"))
    return cases, rows


def main(home: Path) -> None:
    revision = os.environ.get("TRACE_CONTROLS_JSON")
    if revision is not None:
        require(re.fullmatch("[0-9a-f]{40}", revision), "TRACE_CONTROLS_JSON requires a full commit SHA")
    # Both the shared probe and the independent stale-packet audits print progress.
    with redirect_stdout(sys.stderr) if revision else nullcontext():
        exercise = Exercise(Path(BIN).resolve(), Path(DUMPS[1]).resolve(), home)
        tools = tool_digests(exercise.lean) if revision else {}
        cases, rows = controls(exercise, home / "attempts.jsonl")
    if revision:
        packet = dict(diagnostic="trace-controls", revision=revision, run=uuid.uuid4().hex,
                      tools=tools, profiles=DUMPS, flags=FLAGS, ordinary=ORDINARY, cases=cases, groups=groups(rows))
        text = json.dumps(packet, sort_keys=True, separators=(",", ":"), allow_nan=False)
        validate_packet(text, revision, tool_digests(exercise.lean))
        print(text, flush=True)
        return
    for row in rows:
        print(row.setting, row.evidence, row.requests)
    print(f"passed {len(PAIRS)} safety pairs, {len(ORDERED)} ordered lists, {len(REFUSALS)} refusals, 3 stale packets")


if __name__ == "__main__":
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["HOME"] = tmp
        main(Path(tmp))

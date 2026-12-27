"""The pilot's independent expectations. Nothing here is passed to the checker."""
import json
from pathlib import Path
import re
import runpy
import sys

from cases import BIN, CASES, CLI, DUMPS, FLAGS, HERE
from inventory import require
from run import digest


def corpus_contract():
    # corpus.py is a script with positional arguments. Only load its validation
    # functions. Its assertion guard is part of the contract.
    argv = sys.argv
    path = sys.path.copy()
    try:
        sys.argv = ["corpus.py", BIN, ".", "1"]
        sys.path.insert(0, str(CLI))
        return runpy.run_path(str(CLI / "corpus.py"))
    finally:
        sys.argv = argv
        sys.path[:] = path


CORPUS = corpus_contract()
REVISION = "2687d745abe77e86f1a1c9ff54b3692c301113a0"
# One target per model. Settings are zero based after expansion. The source
# lock ties the reachability arguments in the report to these exact programs.
TARGET = {
    "option.present": ("invariant", "present", 2),
    "step.change": ("step_property", "unit", 2),
    "constraint.edge": ("invariant", "wider", 3),
    "fair.property": ("property", "schedule", 3),
    "branch.recover": ("property", "routes_exist", 2),
    "chance.retry": ("property", "delivery_guaranteed", 3),
    "fair.moves": ("property", "moves", 3),
}


# The ordinary engine gives the shortest path to the failing state, step
# or loop. Match state values independently of the source checker.
NEGATIVE_PREFIX = {
    "present": [{"n": 0}, {"n": 2}],
    "unit": [{"n": 0}, {"n": 2}],
    "wider": [{"n": 0}, {"n": 1}, {"n": 2}, {"n": 3}],
    "schedule": [{"n": 0}],
    "routes_exist": [{"route": "PrimaryDown"}, {"route": "StandbySync"}],
    "delivery_guaranteed": [{"delivered": False}],
    "moves": [{"n": 0}, {"n": 2}],
}


def unique(pairs):
    require(len(pairs) == len(dict(pairs)), "duplicate evidence key")
    return dict(pairs)


def read_evidence():
    evidence = HERE / "evidence.json"
    require(digest(evidence) == (HERE / "evidence.sha256").read_text().strip(), "stale or swapped evidence")
    return json.loads(evidence.read_text(), object_pairs_hook=unique)


def validate_run(data):
    require(data["revision"] == REVISION and re.fullmatch("[0-9a-f]{32}", data["run"]), "stale run")
    require(data["flags"] == FLAGS and data["ordinary"] == ["--json", "--no-cache"], "policy drift")
    require(set(data["tools"]) == {BIN, *DUMPS, "lean"} and
            all(re.fullmatch("[0-9a-f]{64}", h) for h in data["tools"].values()), "tool provenance")
    require(data["harness"] == {p: digest(HERE / p) for p in ("cases.py", "run.py", "justfile")}, "stale harness")
    require(data["cases"].keys() == CASES.keys() == TARGET.keys(), "missing or unexpected pair")


def observation(case, entry, model):
    require(case["command"] == [BIN, "check", entry, "--model", model], "wrong command")
    require(case["files"] == {entry: digest(entry)}, "stale source")
    require(case["lowered"] == [None, None], "Rust rejection is not a counterexample")
    code, record = case["answer"]
    r = record["result"]
    require(record == dict(result=r, model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True),
            "wrong envelope")
    require(code == CORPUS["EXIT"][r["status"]], "wrong exit")
    CORPUS["shaped"](r)
    if r["status"] != "unverified":
        receipt = r["receipt"]
        require(all(a["request"] == receipt["request"] and a["model"] == model
                    for a in case["attempts"]), "attempt for another request")
        proposed = r["engine"] == "induction"
        require(any(a["statement"] == receipt["statement"] and a["status"] == r["status"]
                    and (a["route"] == "proposed") == proposed
                    and a["audit"] > 0 and a["replay"] > 0
                    and (a["reason"] == "-" or r["status"] == "verified-projected")
                    for a in case["attempts"]), "audit mismatch")
    return r


def source_target(entry, model, key):
    """Read just the flat model bodies used here. Reject unfamiliar syntax."""
    text = re.sub(r"//[^\n]*", "", Path(entry).read_text())
    models = {}
    for name, body in re.findall(r"\bmodel\s+(\w+)\s*\{([^{}]*)\}", text):
        settings = {}
        for part in body.split(";"):
            part = part.strip()
            if part.startswith(".."):
                settings.update(models[part[2:]])
            elif part:
                field, value = part.split("=", 1)
                settings[field.strip()] = value.strip()
        models[name] = settings
    kind, name, position = TARGET[key]
    if model == "unfair":
        position = 2
    field = {"invariant": "invariants", "step_property": "step_properties", "property": "properties"}[kind]
    settings = models[model]
    require(list(settings)[position] == field and settings[field] == f"[State::{name}]", "wrong source target")
    return kind, name, position


def ordinary(case, kind, name, broken):
    code, stock = case["stock"]
    expected = dict(kind=kind, name="State::" + name) if broken else dict(kind="ok")
    # The ordinary CLI can grade an expected failure as exit zero.
    require(stock["outcome"] == expected and stock["unchecked"] == [] and
            code == int(broken and name != "delivery_guaranteed"), "Rust disagreement")
    states = [step["state"] for step in stock["trace"]]
    require(states == (NEGATIVE_PREFIX[name] if broken else []), "wrong Rust trace")


def check_target(r, kind, name, position, broken):
    if kind == "property":
        part, asks, statement = {
            "routes_exist": ("branching", "branching", "Branch"),
            "delivery_guaranteed": ("chances", "almost-surely", "Prob"),
        }[name]
        block = r[part]
        prop, = block["properties"]
        require(prop["open"] is False, "open target")
        require((prop["position"], prop["index"], prop["asks"]) == (position, 0, asks)
                and block["request"] == r["receipt"]["request"] and CORPUS["readable"](prop),
                "wrong property")
        failure = {"propertyFalse": dict(position=position, index=0)}
    elif kind == "step_property":
        statement = "Step"
        require(r["step_properties"] == dict(position=position, names=[name]), "wrong step")
        failure = {"stepPropertyFalse": dict(slot=0)}
    else:
        statement = "Source"
        failure = {"predicateFalse": dict(slot=0)}
    CORPUS["statement"](r, statement + "StatementV11.Claim")
    require(r.get("failure") == (failure if broken else None), "wrong failure")


def outcome(key, case, entry, model, broken):
    r = observation(case, entry, model)
    kind, name, pos = source_target(entry, model, key)
    ordinary(case, kind, name, broken)
    constraints = [["constraints", 2]] if key == "constraint.edge" else []
    scope = r.get("scope") or dict(constraints=[], pending=[], omitted=[])
    require(scope["constraints"] == constraints and not scope["pending"], "wrong scope")
    status = r["status"]
    if status == "unverified":
        reason = r["reason"]
        require(any(a["model"] == model and a["status"] == status and a["reason"] == reason
                    for a in case["attempts"]), "unmatched refusal")
        if re.search(r"resource|timeout|budget|limit", reason):
            return "resource", reason
        if "disagree" in reason or "stale" in reason:
            raise ValueError(reason)
        if reason.startswith("hidden:"):
            return "unsupported", "The checker cannot certify a violation at an excluded successor"
        return "unknown", reason
    if status == "verified-projected":
        require(key in ("fair.property", "fair.moves"), "unexpected projection")
        omitted = [["fairness", 2]] if pos == 3 else []
        require(scope["omitted"] == omitted + [["properties", pos]], "wrong exclusions")
        CORPUS["statement"](r, "SourceStatementV11.Claim")
        reason = "binder with a step predicate" if key == "fair.moves" else "no temporal or fair refinement certificate selected"
        require(any(reason in a["reason"] and a["route"] == "whole" for a in case["attempts"]), reason)
        cause = ("The binder contains a step predicate" if key == "fair.moves"
                 else "The checker selected no temporal certificate for the fairness request")
        return "partial", cause
    want = "verified-full-constrained" if constraints else "verified-full"
    require(status == ("refuted" if broken else want), "wrong verdict")
    require("engine_comparison" not in r, "comparison unavailable")
    check_target(r, kind, name, pos, broken)
    if broken and kind != "property":
        require(r["states"] == len(case["stock"][1]["trace"]), "trace mismatch")
    omitted = [["expect", 4]] if model == "scheduler_can_refuse" else []
    require(scope["omitted"] == omitted, "omitted target")
    if omitted:
        return "partial", "Delivery proved and refuted as requested. Test-only expect@4 remains outside the negative claim"
    return "checked", ""


def evaluate(data):
    validate_run(data)
    results = {}
    for key, pair in data["cases"].items():
        checks = [outcome(key, case, entry, model, i == 1)
                  for i, (case, (entry, model)) in enumerate(zip(pair, CASES[key], strict=True))]
        for category in ("resource", "unknown", "unsupported", "partial", "checked"):
            reasons = dict.fromkeys(why for status, why in checks if status == category)
            if reasons:
                results[key] = category, ". ".join(reasons) + "." if any(reasons) else "Both duties answered."
                break
    return results

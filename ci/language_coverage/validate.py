"""Independent fixed-instance expectations. Nothing here is passed to the checker."""
from datetime import date
import json
import math
from pathlib import Path
import re
import runpy
import sys

from cases import BIN, CASES, CLI, DUMPS, FLAGS, HERE
from inventory import require
from expansion import BASELINE, CANDIDATES, additions, files
from measured import EXERCISES, PREDICATE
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


ALL = CASES | additions()
LINEAR = {name for stem, name, _ in EXERCISES.values() if stem == "linear"}
HISTORY = {name for stem, name, _ in EXERCISES.values() if stem == "history_pairs"}
TEMPORAL = ("via_helper", "via_closure", "via_result", "free_goal", "inline_goal")
FAIR_EXIT = ("weak_exit", "strong_exit")
for key, (stem, name, _) in EXERCISES.items():
    name = PREDICATE.get(key, name)
    if stem in ("linear", *TEMPORAL, *FAIR_EXIT):
        TARGET[key] = ("property", name, 3)
        continue
    if stem == "history_pairs":
        TARGET[key] = ("property", name, 2)
        continue
    TARGET[key] = ("property", name, 3 if name == "visits" else 4) if name in ("visits", "bounded") else ("invariant", name, 2)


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


for key, (_, name, _) in EXERCISES.items():
    name = PREDICATE.get(key, name)
    NEGATIVE_PREFIX[name] = [{"n": 0}, {"n": 2}]
NEGATIVE_PREFIX["starts"] = [{"n": 1}]
# Rust reports the trigger for a missed deadline. The checked trace
# continues through the detour to the state beyond the deadline.
DEADLINES = {"on_time": [{"n": 0}], "respond_again": [{"n": 0}, {"n": 1}]}
for name in HISTORY:
    NEGATIVE_PREFIX[name] = [{"n": 0}, {"n": 3}, {"n": 2}]
for name in ("after_start", "excluded"):
    NEGATIVE_PREFIX[name] = [{"n": 0}, {"n": 3}]
# Stuttering at 3 already gives the weak previous operator an unsafe predecessor.
NEGATIVE_PREFIX["initial_or_safe"] = [{"n": 0}, {"n": 3}, {"n": 3}]
NEGATIVE_PREFIX.update(DEADLINES)
for name in FAIR_EXIT:
    NEGATIVE_PREFIX[name] = [{"n": 0}]
NEGATIVE_PREFIX["wraps"] = [{"n": {"type": "u8", "value": v}} for v in ("254", "253")]
NEGATIVE_PREFIX["bounded"] = [{"n": 0}, {"n": -1}]


def unique(pairs):
    require(len(pairs) == len(dict(pairs)), "duplicate evidence key")
    return dict(pairs)


def read_evidence():
    evidence = HERE / "evidence.json"
    require(digest(evidence) == (HERE / "evidence.sha256").read_text().strip(), "stale or swapped evidence")
    return json.loads(evidence.read_text(), object_pairs_hook=unique)


def snapshot():
    lock = json.loads((HERE / "snapshot.lock").read_text(), object_pairs_hook=unique)
    path = HERE / "snapshot.json"
    require(digest(path) == lock["sha256"], "stale or swapped snapshot")
    data = json.loads(path.read_text(), object_pairs_hook=unique)
    require(data["run"] == lock["run"] and data["revision"] == lock["revision"], "wrong snapshot")
    return data


def snapshot_cases(data):
    # The new registry includes the old one by hash. Only the pinned run can
    # use the old collector inputs, and it must still have every old pair.
    if data["harness"]["expansion.py"] == digest(HERE / "measured.py"):
        return BASELINE
    return ALL


def validate_run(data, revision, selected):
    require(re.fullmatch("[0-9a-f]{40}", revision) and data["revision"] == revision
            and re.fullmatch("[0-9a-f]{32}", data["run"]), "stale run")
    date.fromisoformat(data["date"])
    require(data["flags"] == FLAGS and data["ordinary"] == ["--json", "--no-cache"], "policy drift")
    require(set(data["tools"]) == {BIN, *DUMPS, "lean"} and
            all(re.fullmatch("[0-9a-f]{64}", h) for h in data["tools"].values()), "tool provenance")
    require(selected and set(selected) == data["cases"].keys() <= ALL.keys(), "missing or unexpected pair")
    if revision == REVISION:
        # The original frozen evidence lock includes the old collector hashes.
        require(set(selected) == CASES.keys(), "invalid pilot")
        return
    inputs = ("cases.py", "run.py", "expansion.py", "justfile")
    expected = {p: digest(HERE / p) for p in inputs}
    if snapshot_cases(data) is BASELINE:
        pinned = snapshot()
        require((revision, data["run"]) == (pinned["revision"], pinned["run"])
                and set(selected) <= BASELINE.keys(), "stale harness")
        expected["expansion.py"] = digest(HERE / "measured.py")
    # Only the locked historical run can carry an older inventory. Always
    # validate its fixtures and executable inputs against this checkout.
    inventory_files = ("catalog.tsv", "sources.sha256")
    current = {p: digest(HERE / p) for p in inventory_files}
    if any(data["harness"].get(p) != h for p, h in current.items()):
        pinned = snapshot()
        require((revision, data["run"]) == (pinned["revision"], pinned["run"]), "stale harness")
        current = {p: pinned["harness"][p] for p in inventory_files}
        require(all(re.fullmatch("[0-9a-f]{64}", h) for h in current.values()), "invalid inventory hashes")
    require(data["harness"] == expected | current, "stale harness")
    cost = data["measurement"]
    seconds = cost["wall_seconds"]
    require(type(seconds) in (float, int) and math.isfinite(seconds) and seconds > 0
            and type(cost["peak_child_kib"]) is int and cost["peak_child_kib"] > 0
            and isinstance(cost["runner"], str) and cost["runner"], "bad measurement")


def envelope(case, entry, model):
    require(case["command"] == [BIN, "check", entry, "--model", model], "wrong command")
    require(case["files"] == {path: digest(path) for path in files(entry)}, "stale source")
    default, experimental = case["lowered"]
    require(experimental is None, "Rust rejection is not a counterexample")
    if entry == str(HERE / "destructure.spock"):
        require("unsupported struct patterns" in str(default), "unexpected default profile")
    else:
        require(default is None, "default profile rejected source")
    code, record = case["answer"]
    r = record["result"]
    require(record == dict(result=r, model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True)
            and record["unsigned"] is True and record["experimental"] is True, "wrong envelope")
    require(type(code) is int and code == CORPUS["EXIT"][r["status"]], "wrong exit")
    # The corpus judge reads both copies when the receipt names a fair reachability claim.
    receipt = r.get("receipt")
    if isinstance(receipt, dict):
        require(("fair_reach" in receipt) == ("fair_reach" in r), "fair_reach receipt/result mismatch")
    CORPUS["shaped"](r)
    return r


def has_audit(attempt):
    return all(type(attempt[k]) is int and attempt[k] > 0 for k in ("audit", "replay"))


def compatible_proposal(proposal, final, result):
    if (proposal["status"] == "unverified" or proposal["route"] != "proposed" or final["route"] != "whole"
            or proposal["statement"] != "SourceStatementV11.Claim" or not has_audit(proposal)):
        return False
    if proposal["status"] == "verified-full-constrained":
        return (final["status"] == proposal["status"] and final["statement"] == proposal["statement"]
                and proposal["reason"] == "-")
    if proposal["status"] != "verified-projected" or not isinstance(proposal["reason"], str):
        return False
    # A safety proposal can leave the same settings open, or the finite
    # property verdict can settle a duty the proposal omitted.
    if final["status"] == "verified-projected":
        return (final["statement"] == proposal["statement"] and isinstance(final["reason"], str)
                and proposal["reason"].partition(" (")[0] == final["reason"].partition(" (")[0])
    if "branching" not in result and "chances" not in result:
        return False
    prop, = CORPUS["about_properties"](result)["properties"]
    omitted = [["properties", prop["position"]], *result.get("scope", {}).get("omitted", [])]
    return projection_matches(proposal, omitted)


def projection_matches(attempt, omitted):
    # Newer logs also locate each omitted setting in the source.
    if not isinstance(attempt["reason"], str):
        return False
    settings = attempt["reason"].partition(" (")[0]
    settings = re.sub(r" at [^,]+ bytes \d+\.\.\d+", "", settings)
    return settings == "projected: " + ", ".join(f"{name}@{pos}" for name, pos in omitted)


def final_audit(attempts, result, routes):
    status = result["status"]
    require(attempts, "audit mismatch")
    if status == "verified-projected" and result["engine"] == "finite":
        # Failed progress search leaves the finite projection in force.
        last = attempts[-1]
        omitted = result["scope"]["omitted"]
        if (len(attempts) > 1 and last["status"] == "unverified" and last["route"] == "progress"
                and last["statement"] == "-" and {"fairness", "properties"} <= {k for k, _ in omitted}):
            attempts = attempts[:-1]
        # The driver can try the finite route before induction. On equal
        # projections it returns the finite verdict in either order.
        if (len(attempts) >= 2 and attempts[-1]["status"] == status
                and attempts[-1]["route"] == "proposed" and attempts[-2]["route"] == "whole"):
            attempts = [*attempts[:-2], attempts[-1], attempts[-2]]
    earlier, final = attempts[:-1], attempts[-1]
    if earlier and compatible_proposal(earlier[-1], final, result):
        earlier = earlier[:-1]
    require(all(a["status"] == "unverified" for a in earlier), "multiple verdicts")
    require(final["statement"] == result["receipt"]["statement"] and final["status"] == status
            and final["route"] in routes and has_audit(final), "audit mismatch")
    if status == "verified-projected":
        require(projection_matches(final, result["scope"]["omitted"]), "audit mismatch")
    else:
        require(final["reason"] == "-", "audit mismatch")


def observation(case, entry, model):
    r = envelope(case, entry, model)
    if r["status"] != "unverified":
        receipt = r["receipt"]
        # The corpus checks the hex format after converting the request to text.
        require(isinstance(receipt["request"], str), "invalid request digest")
        require(all(a["request"] == receipt["request"] and a["model"] == model
                    for a in case["attempts"]), "attempt for another request")
        routes = {"whole", "edge", "spans", "spansC", "slots", "orbit"}
        if r["status"] == "refuted" and model in ("visits_bad", "bounded_bad", "unfair", "missing"):
            routes = {"round" if model == "bounded_bad" else "lasso"}
        if Path(entry).stem in ("linear", *TEMPORAL, *FAIR_EXIT):
            routes = {"lasso" if r["status"] == "refuted" else "whole"}
        if entry == str(HERE / "history_pairs.spock"):
            routes = {"miss" if r["status"] == "refuted" else "whole"}
        if r["status"] == "refuted-at-excluded-successor":
            routes = {"excluded_successor"}
        if r["engine"] == "induction":
            routes = {"proposed"} if receipt.get("invariants") == "proposed" else {"symbolic"}
            if "progress" in r:
                routes = {"progress"}
        final_audit(case["attempts"], r, routes)
    return r


def source_expression(name: str) -> str:
    return {"free_goal": "free_goal", "inline_goal": "eventually(State::done)"}.get(name, f"State::{name}")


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
    if model == "unfair" or model in {target + "_bad" for target in FAIR_EXIT}:
        position = 2
    field = {"invariant": "invariants", "step_property": "step_properties", "property": "properties"}[kind]
    settings = models[model]
    expression = source_expression(name)
    require(list(settings)[position] == field and settings[field] == f"[{expression}]", "wrong source target")
    return kind, name, position


def same_json(actual, expected):
    # Python equality treats False, 0 and 0.0 as interchangeable in nested states.
    return json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)


def ordinary(case, kind, name, broken):
    code, stock = case["stock"]
    label = {"free_goal": "free_goal", "inline_goal": "property 1"}.get(name, "State::" + name)
    expected = dict(kind=kind, name=label) if broken else dict(kind="ok")
    # The ordinary CLI can grade an expected failure as exit zero.
    require(type(code) is int and stock["outcome"] == expected and stock["unchecked"] == [] and
            code == int(broken and name != "delivery_guaranteed"), "Rust disagreement")
    if not broken or kind != "property" or name in HISTORY:
        require(stock.get("back_to") is None, "unexpected Rust loop")
    elif name in LINEAR:
        require(same_json(stock.get("back_to"), None if name == "starts" else 0), "wrong Rust loop")
    elif name in ("visits", "bounded", "moves", "schedule", *TEMPORAL, *FAIR_EXIT):
        require(same_json(stock["back_to"], 0), "wrong Rust loop")
    states = [step["state"] for step in stock["trace"]]
    # Names may repeat in unrelated fixtures. History traces apply only to properties.
    prefix = [{"n": 0}, {"n": 2}] if kind == "invariant" and name in HISTORY else NEGATIVE_PREFIX[name]
    require(same_json(states, prefix if broken else []), "wrong Rust trace")


def check_target(r, kind, name, position, broken):
    if kind == "property":
        part, asks, statement = {
            **{target: ("temporal", None, "Temporal") for target in LINEAR},
            "exchanges": ("behavior", None, "Behavior"),
            "odd": ("behavior", None, "Behavior"),
            **{target: ("past", {"within": 1} if target in DEADLINES else "past", "Past")
               for target in HISTORY},
            **{target: ("temporal", None, "Temporal") for target in TEMPORAL},
            **{target: ("behavior", None, "Behavior") for target in FAIR_EXIT},
            "visits": ("behavior", None, "Behavior"),
            "bounded": ("confined", None, "Confined"),
            "moves": ("behavior", None, "Behavior"),
            "schedule": ("behavior", None, "Behavior"),
            "routes_exist": ("branching", "branching", "Branch"),
            "delivery_guaranteed": ("chances", "almost-surely", "Prob"),
        }[name]
        block = r[part]
        prop, = block["properties"]
        require(prop["open"] is False, "open target")
        require((prop["position"], prop["index"], prop.get("asks")) == (position, 0, asks)
                and block["request"] == r["receipt"]["request"] and CORPUS["readable"](prop, part == "confined"),
                "wrong property")
        if part == "behavior":
            fair = CORPUS["fair_evidence"](r)
            expected = [dict(index=0, names=[], position=2, strong=False, values=[])] if position == 3 else []
            require(not fair["vacant"] and fair["fairness"] == expected, "wrong fairness")
        if name in LINEAR and broken:
            # Rust stops at the initial failure. The certificate also shows the fair continuation.
            states = [{"n": 1}, {"n": 0}] if name == "starts" else NEGATIVE_PREFIX[name]
            require(same_json(block["lasso"], dict(back=0, states=states)) and r["states"] == 2, "wrong linear loop")
        if name in HISTORY and broken:
            states = NEGATIVE_PREFIX[name]
            if name in DEADLINES:
                states = states + [{"n": 3}, {"n": 2}]
            require(same_json(block["lasso"], dict(back=None, states=states))
                    and r["states"] == len(states), "wrong past trace")
        if name in ("visits", "bounded", "moves", *TEMPORAL) and broken:
            require(same_json(block["lasso"], dict(back=0, states=NEGATIVE_PREFIX[name]))
                    and r["states"] == 2, "wrong counterexample loop")
        if name in ("schedule", *FAIR_EXIT) and broken:
            require(same_json(block["lasso"], dict(back=None, states=NEGATIVE_PREFIX[name]))
                    and r["states"] == 1, "wrong stuttering counterexample")
        failure = {"propertyFalse": dict(position=position, index=0)}
    elif kind == "step_property":
        statement = "Step"
        require(r["step_properties"] == dict(position=position, names=[name]), "wrong step")
        failure = {"stepPropertyFalse": dict(slot=0)}
    else:
        statement = "Source"
        failure = {"predicateFalse": dict(slot=0)}
    claim = statement + "StatementV11.Claim"
    CORPUS["statement"](r, claim)
    require(r.get("failure") == (failure if broken else None), "wrong failure")


def outcome(key, case, entry, model, broken):
    if key in CANDIDATES:
        from candidate_checks import check
        check(key, case, entry, model, broken)
        return "checked", ""
    r = observation(case, entry, model)
    kind, name, pos = source_target(entry, model, key)
    ordinary(case, kind, name, broken)
    constraints = [["constraints", 2]] if key in ("constraint.edge", "constrained.fair.visits") else []
    scope = r.get("scope") or dict(constraints=[], pending=[], omitted=[])
    require(scope["constraints"] == constraints and not scope["pending"], "wrong scope")
    status = r["status"]
    if status == "unverified":
        reason = r["reason"]
        require(any(a["model"] == model and a["status"] == status and a["reason"] == reason
                    for a in case["attempts"]), "unmatched refusal")
        if re.search(r"disagree|stale|mismatch", reason, re.I):
            raise ValueError(reason)
        if re.search(r"resource|timeout|budget|limit", reason, re.I):
            return "resource", reason
        if key == "constraint.edge" and reason == "hidden: the constraints exclude a state that breaks an invariant":
            return "unsupported", "The checker cannot certify a violation at an excluded successor"
        return "unknown", reason
    if status == "verified-projected":
        require(key in ("fair.property", "fair.moves"), "unexpected projection")
        omitted = [["fairness", 2]] if pos == 3 else []
        require(scope["omitted"] == omitted + [["properties", pos]], "wrong exclusions")
        CORPUS["statement"](r, "SourceStatementV11.Claim")
        reason = "binder with a step predicate" if key == "fair.moves" else "no temporal or fair refinement certificate selected"
        require(any(a["status"] == status and a["route"] == "whole" and reason in a["reason"]
                    for a in case["attempts"]), reason)
        cause = ("The binder contains a step predicate" if key == "fair.moves"
                 else "The checker selected no temporal certificate for the fairness request")
        return "partial", cause
    if broken and key == "constraint.edge":
        require(status == "refuted-at-excluded-successor", "expected a raw excluded edge")
        CORPUS["statement"](r, "ExcludedStatementV11.Claim")
        trace = [step["state"] for step in case["stock"][1]["trace"]]
        expected = dict(constraints=constraints, invariant=0, trace=trace)
        require(same_json(r["excluded_successor"], expected), "wrong excluded edge or invariant")
        return "checked", ""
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


def evaluate(data, revision=REVISION, selected=CASES):
    validate_run(data, revision, selected)
    results = {}
    for key, pair in data["cases"].items():
        checks = [outcome(key, case, entry, model, i == 1)
                  for i, (case, (entry, model)) in enumerate(zip(pair, ALL[key], strict=True))]
        for category in ("resource", "unknown", "unsupported", "partial", "checked"):
            reasons = dict.fromkeys(why for status, why in checks if status == category)
            if reasons:
                results[key] = category, ". ".join(reasons) + "." if any(reasons) else "Both duties answered."
                break
    return results

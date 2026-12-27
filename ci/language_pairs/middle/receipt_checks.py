"""Strict receipt checks for single-target paired source diagnostics."""
import json

from cases import BIN
from expansion import files
from inventory import require
from run import digest
from validate import CORPUS, observation


def exact(actual, expected, message):
    # Position zero is not the JSON value false. Compare objects independently of key order.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def audited(case, model, result, statement, route):
    record = case["answer"][1]
    require(record["experimental"] is True and record["unsigned"] is True, "wrong profile flags")
    if result["status"] == "refuted":
        require(type(result["states"]) is int and result["states"] > 0, "wrong trace length")
    request = CORPUS["statement"](result, statement)
    require(isinstance(request, str) and set(result["receipt"]) == {"statement", "request"}, "wrong receipt")
    attempts = case["attempts"]
    require(attempts and all(a["model"] == model and a["request"] == request for a in attempts),
            "attempt for another request")
    require(all(a["status"] == "unverified" for a in attempts[:-1]), "multiple verdicts")
    last = attempts[-1]
    require(last["statement"] == statement and last["status"] == result["status"]
            and last["route"] == route and last["reason"] == "-"
            and all(type(last[k]) is int and last[k] > 0 for k in ("audit", "replay")), "audit mismatch")


def composed_invariant(case, entry, model, broken, expected):
    """The fixture supplies the expected composition independently of the reported statement."""
    result = observation(case, entry, model)
    require(result["engine"] == "finite" and result["status"] == ("refuted" if broken else "verified-full"),
            "wrong invariant verdict")
    require(("failure" in result) == broken, "unexpected failure field")
    require(expected.keys() & {"handlers", "generics"}, "missing composition")
    exact({k: result[k] for k in result.keys() & CORPUS["PARTS"].keys()}, expected, "wrong composition")
    exact(result.get("failure"), {"predicateFalse": {"slot": 0}} if broken else None, "wrong invariant slot")
    statement = "ComposeStatementV11.ImportClaim" if "imports" in expected else "ComposeStatementV11.Claim"
    # Compose covers steps even without listed step properties (Select.finish and Report.route).
    route = "spansC" if broken and result["states"] > 1 else "whole"
    audited(case, model, result, statement, route)


def _map_observation(case, entry, model):
    """A single failed refinement request. The general matrix route list excludes map."""
    require(case["command"] == [BIN, "check", entry, "--model", model], "wrong command")
    require(case["files"] == {path: digest(path) for path in files(entry)}, "stale source")
    require(case["lowered"] == [None, None], "source rejected at lowering")
    code, record = case["answer"]
    result = record["result"]
    require(record == dict(result=result, model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True),
            "wrong envelope")
    require(type(code) is int and code == CORPUS["EXIT"]["refuted"] and result["status"] == "refuted"
            and result["engine"] == "finite", "wrong map verdict")
    CORPUS["shaped"](result)
    audited(case, model, result, "RefineStatementV11.Claim", "map")
    return result


def refinement(case, entry, model, expected, failure):
    if failure is None:
        result = observation(case, entry, model)
        CORPUS["statement"](result, "RefineStatementV11.Claim")
    else:
        result = _map_observation(case, entry, model)
        where = dict(position=expected["position"], index=expected["index"])
        require(failure in ({"refinementStart": where}, {"refinementStep": where}), "wrong map failure")
        exact(result["failure"], failure, "wrong refinement occurrence")
    require(result.keys() & CORPUS["PARTS"].keys() == {"refinements"}, "unexpected map evidence")
    exact(result["refinements"], [expected], "wrong refinement target")
    CORPUS["requests"](result)

"""Strict receipt checks for single-target paired source diagnostics."""
import json
from pathlib import Path

from cases import BIN
from expansion import files
from inventory import require
from run import digest
from validate import CORPUS, check_target, observation


def exact(actual, expected, message):
    # Position zero is not the JSON value false. Compare objects independently of key order.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def proof_routes(result):
    if result["engine"] == "induction":
        return {"proposed"} if result["receipt"].get("invariants") == "proposed" else {"symbolic"}
    return {"whole", "slots"}


def audited(case, model, result, statement, routes, failure=None, *, omission=None, reason="-"):
    """Bind the verdict, scope and final audit to the independently requested target."""
    record = case["answer"][1]
    require(record["experimental"] is True and record["unsigned"] is True, "wrong profile flags")
    require("engine_comparison" not in result, "unexpected engine comparison")
    positive = "verified-projected" if omission else "verified-full"
    status = "refuted" if failure is not None else positive
    require(result["status"] == status, "wrong verdict")
    require(("failure" in result) == (failure is not None), "unexpected failure field")
    exact(result.get("failure"), failure, "wrong failure")
    if failure is not None:
        # Every broken pair has the same two-state prefix, checked against ordinary Spock.
        require(result["engine"] == "finite" and type(result["states"]) is int and result["states"] == 2,
                "wrong counterexample")
    omitted = [omission["setting"]] if omission else []
    scope = dict(constraints=[], omitted=omitted, pending=[]) if status != "verified-full" else {}
    exact(result.get("scope", {}), scope, "wrong scope")
    require(("omissions" in result) == bool(omission), "missing or unexpected omission")
    if omission:
        exact(result["omissions"], [omission], "wrong omission")

    request = CORPUS["statement"](result, statement)
    fields = {"statement", "request"}
    if result["engine"] == "induction" and "invariants" in result["receipt"]:
        require(result["receipt"]["invariants"] in ("proposed", "declared"), "wrong invariant source")
        fields.add("invariants")
    require(isinstance(request, str) and set(result["receipt"]) == fields, "wrong receipt")
    attempts = case["attempts"]
    require(attempts and all(a["model"] == model and a["request"] == request for a in attempts),
            "attempt for another request")

    def matches(attempt, allowed):
        return (attempt["statement"] == statement and attempt["status"] == status
                and attempt["route"] in allowed and attempt["reason"] == reason
                and all(type(attempt[k]) is int and attempt[k] > 0 for k in ("audit", "replay")))

    # The driver retries a projected proposal on the finite route. The proposal
    # may precede the final audit only when it attests to the same projection.
    earlier = attempts[:-1]
    if status == "verified-projected" and earlier and earlier[-1]["status"] == status:
        require(matches(earlier[-1], {"proposed"}), "mismatched projected proposal")
        earlier = earlier[:-1]
    require(all(a["status"] == "unverified" for a in earlier), "multiple verdicts")
    require(matches(attempts[-1], routes), "audit mismatch")


def invariant(case, entry, model, name, broken):
    result = observation(case, entry, model)
    check_target(result, "invariant", name, 2, broken)
    require(not result.keys() & CORPUS["PARTS"].keys(), "unexpected invariant evidence")
    failure = {"predicateFalse": {"slot": 0}} if broken else None
    audited(case, model, result, "SourceStatementV11.Claim", {"spans"} if broken else proof_routes(result), failure)


def deadlock(case, entry, model, broken, position):
    result = observation(case, entry, model)
    require(result["engine"] == "finite" and not result.keys() & CORPUS["PARTS"].keys(),
            "unexpected deadlock evidence")
    omission = dict(setting=["expect", position], reason={"test-expectation": "deadlock"})
    reason = "-"
    if not broken:
        setting = b"expect = deadlock;"
        source = Path(entry).read_bytes()
        require(source.count(setting) == 1, "ambiguous expectation")
        start = source.index(setting)
        reason = (f"projected: expect@{position} at {entry} bytes {start}..{start + len(setting)} "
                  "(test expectation outside the claim)")
    audited(case, model, result, "SourceStatementV11.Claim", {"spans"} if broken else {"whole"},
            "deadlock" if broken else None, omission=omission, reason=reason)


def composed_invariant(case, entry, model, broken, expected):
    """The fixture supplies the expected composition independently of the reported statement."""
    # Match the target independently of whether the installed corpus schema can read it.
    result = case["answer"][1]["result"]
    require(expected.keys() & {"handlers", "generics"}, "missing composition")
    exact({k: result[k] for k in result.keys() & CORPUS["PARTS"].keys()}, expected, "wrong composition")
    observation(case, entry, model)
    require(result["engine"] == "finite", "wrong invariant engine")
    statement = "ComposeStatementV11.ImportClaim" if "imports" in expected else "ComposeStatementV11.Claim"
    # Compose covers steps even without listed step properties (Select.finish and Report.route).
    failure = {"predicateFalse": {"slot": 0}} if broken else None
    audited(case, model, result, statement, {"spansC"} if broken else {"whole"}, failure)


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
    return result


def refinement(case, entry, model, expected, failure):
    if failure is None:
        result = observation(case, entry, model)
        routes = proof_routes(result)
    else:
        result = _map_observation(case, entry, model)
        where = dict(position=expected["position"], index=expected["index"])
        require(failure in ({"refinementStart": where}, {"refinementStep": where}), "wrong map failure")
        routes = {"map"}
    require(result.keys() & CORPUS["PARTS"].keys() == {"refinements"}, "unexpected map evidence")
    exact(result["refinements"], [expected], "wrong refinement target")
    CORPUS["requests"](result)
    audited(case, model, result, "RefineStatementV11.Claim", routes, failure)

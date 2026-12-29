"""Black-box CLI measurements. Only this test harness reads expected outcomes."""
from collections import Counter
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
from math import ceil, isfinite
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from time import perf_counter_ns
from types import SimpleNamespace

import check
from smoke import PROFILE

# Every check of a claim here is an assertion, also for a caller that loads this as a module.
if not __debug__:
    sys.exit("corpus checks require assertions")


def unique_fields(pairs: list[tuple[str, object]]) -> dict:
    fields = {}
    for name, value in pairs:
        if name in fields:
            raise ValueError(f"duplicate JSON field {name!r}")
        fields[name] = value
    return fields


def finite_number(token: str) -> float:
    value = float(token)
    if not isfinite(value):
        raise ValueError(f"nonfinite JSON number {token}")
    return value


def decode_record(raw: str | bytes) -> dict:
    return json.loads(raw, object_pairs_hook=unique_fields, parse_constant=finite_number, parse_float=finite_number)


judge = runpy.run_path(str(check.HERE.parent / "v11/differential.py"))["judge"]
# The shared judge reads its own stock response. Bind only this runpy instance, never the process-wide json module.
judge.__globals__["json"] = SimpleNamespace(loads=decode_record)

sys.path.append(str(check.HERE.parent))
from worker_limit import limited  # noqa: E402

ROOT = check.HERE.parents[4]
BINARY = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
WORKERS = int(sys.argv[3])
Key = tuple[str, str]


def ledger(path: str) -> dict[Key, dict[str, str]]:
    with (check.HERE.parent / path).open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    indexed = {(r["entry"], r["model"]): r for r in rows}
    assert len(indexed) == len(rows), "duplicate identity"
    return indexed


ALL = ledger("census/unified/unified.tsv")
EXPECTED = ledger("review/outcomes.tsv")
COVERAGE = ledger("census/unified/coverage.tsv")
CURRENT = ledger("ledger/coverage.tsv")
# The ordinary check lists every state. A symbolic proof may be of a model with more than this.
SEARCHABLE = 1_000_000
EXIT = {"verified-full": 0, "verified-full-constrained": 0, "verified-projected": 0,
        "refuted": 1, "refuted-at-excluded-successor": 1, "unverified": 15, "assumptions-checked": 0, "assumptions-refuted": 1}


# A run stops by default at 10 minutes or 8 GB, which is for a user's own machine. On a hosted runner each has the whole
# machine, and a little less time than `invoke` waits.
HOSTED = ("--experimental-source-seconds", "7000", "--experimental-source-memory", "16G")


def invoke(key: Key, home: Path, mode: str) -> dict:
    entry, model = key
    cmd = [BINARY, "check", entry, "--model", model,
           "--experimental-source-certificate", "--experimental-allow-projection", *(HOSTED if mode == "hosted" else ())]
    start = perf_counter_ns()
    proc = subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, HOME=str(home)),
                          capture_output=True, timeout=7200)
    ms = (perf_counter_ns() - start) // 1_000_000
    assert not proc.stderr, (key, proc.stderr[:500])
    record = decode_record(proc.stdout)
    result = record.pop("result")
    assert record.get("experimental") is True and record.get("unsigned") is True
    assert record == dict(experimental=True, unsigned=True, model=model, profile=PROFILE)
    status = result["status"]
    assert proc.returncode == EXIT[status]
    shaped(result)
    if "projected_rank" in result and result["projected_rank"]["selection"]["model"] != model:
        raise AssertionError(("projected ranking model drift", key, result))
    if "continuation" in result:
        # Hosted rows also pass through here, before they are saved for a later ledger comparison.
        parity(key, result)
    row = dict(entry=entry, model=model, ms=ms, result=result)
    print(mode, entry, model, ms, status, result.get("reason", ""), flush=True)
    return row


def shaped(result: dict) -> None:
    """What every result has, by its status. Any other status is none."""
    receipt = result.get("receipt")
    if "projected_rank" in result or isinstance(receipt, dict) and "projected_rank" in receipt:
        projected_rank(result, receipt)
    status = result["status"]
    assert status in EXIT, result
    if status == "unverified":
        assert result["reason"] and set(result) == {"status", "scope", "reason"}, result
        return
    evidenced(result)
    if stateless(result):
        # A claim about assumptions is about no state, so it has no scope, no trace and no engine.
        assert result["semantics"] == "v1.1", result
        assert isinstance(result["assumptions"], list) and result["assumptions"], result
        assert set(result) - {"failure"} == {"status", "semantics", "assumptions", "omitted", "receipt"}, result
        statement(result, "AssumeStatementV11.Claim")
    else:
        assert (result["engine"], result["semantics"]) in (("finite", "v1.1"), ("induction", "v1.1")), result
        if "engine_comparison" in result:
            assert result["engine_comparison"] == "not-compared", result
        assert result.keys() <= {"status", "engine", "semantics", "receipt", "scope", "failure", "states",
                                 "engine_comparison", "omissions"} | PARTS.keys()
        assert ("states" in result) == (status in ("refuted", "refuted-at-excluded-successor")) and ("scope" in result) == (status != "verified-full"), result
        if "scope" in result:
            scope = result["scope"]
            assert isinstance(scope, dict) and set(scope) == {"omitted", "constraints", "pending"}, result
        if "omissions" in result:
            expectation_omission(result)
        parts(result)


def expectation_omission(result: dict) -> None:
    """The CLI checks the word against the source. Here the wrapper must explain exactly the listed expect."""
    assert result["status"] in ("verified-projected", "refuted") and "conditional_recurrence" not in result, result
    explanations = result["omissions"]
    assert isinstance(explanations, list) and len(explanations) == 1, result
    one = explanations[0]
    assert isinstance(one, dict) and set(one) == {"setting", "reason"}, result
    reason = one["reason"]
    assert isinstance(reason, dict) and set(reason) == {"test-expectation"}, result
    assert reason["test-expectation"] in ("ok", "deadlock", "empty_init"), result
    setting = one["setting"]
    assert isinstance(setting, list) and len(setting) == 2 and setting[0] == "expect" and count(setting[1]), result
    omitted = result["scope"]["omitted"]
    assert isinstance(omitted, list) and all(isinstance(s, list) and len(s) == 2 and isinstance(s[0], str)
                                            and count(s[1]) for s in omitted), result
    assert [s for s in omitted if s[0] == "expect" or s[1] == setting[1]] == [setting], result


def projected_rank(result: dict, receipt: object) -> None:
    """Evidence about one rank. It never closes a setting in widened()."""
    proof = result.get("projected_rank")
    if (not isinstance(receipt, dict) or set(receipt) != {"statement", "request", "projected_rank"}
            or set(result) != {"receipt", "status", "engine", "scope", "semantics", "projected_rank"}
            or result["engine"] != "finite" or result["status"] != "verified-projected"
            or result["semantics"] != "v1.1" or receipt["statement"] != "SourceStatementV11.Claim"
            or not isinstance(receipt["request"], str) or not isinstance(proof, dict)
            or json.dumps(receipt["projected_rank"], sort_keys=True) != json.dumps(proof, sort_keys=True)):
        raise AssertionError(("projected ranking receipt", result))
    selection = proof.get("selection")
    if not isinstance(selection, dict):
        raise AssertionError(result)
    try:
        check.projected_receipt(proof, receipt["request"], selection.get("model"), selection, result["scope"])
    except check.Refusal as error:
        raise AssertionError(result) from error


def statement(result: dict, name: str) -> str:
    """The receipt of a claim, which names its statement and the request that it answers."""
    receipt = result.get("receipt")
    assert isinstance(receipt, dict), ("no receipt", result)
    # A proof by induction also says whose invariants it stands on. An older claim does not.
    whose = receipt.get("invariants")
    assert whose is None or result.get("engine") == "induction" and whose in ("proposed", "declared"), ("no receipt", result)
    assert ("continuation" in receipt) == ("continuation" in result), ("missing continuation", result)
    if name == "RecurrenceStatementV11.Claim":
        assert "conditional_recurrence" in receipt, result
        assert json.dumps(receipt["conditional_recurrence"], sort_keys=True) == json.dumps(
            result.get("conditional_recurrence"), sort_keys=True), result
    else:
        assert "conditional_recurrence" not in receipt and "conditional_recurrence" not in result, result
    if name == "FairReachStatementV11.Claim":
        assert set(receipt) == {"fair_reach", "request", "statement"}, result
        assert json.dumps(receipt["fair_reach"], sort_keys=True) == json.dumps(result["fair_reach"], sort_keys=True), result
    else:
        assert "fair_reach" not in receipt and "fair_reach" not in result, result
    if name == "ExcludedStatementV11.Claim":
        assert set(receipt) == {"request", "statement", "excluded_successor"}, result
        assert json.dumps(receipt["excluded_successor"], sort_keys=True) == json.dumps(
            result.get("excluded_successor"), sort_keys=True), result
    else:
        assert "excluded_successor" not in receipt and "excluded_successor" not in result, result
    if "trace" in receipt or "trace" in result or "hidden" in result:
        trace_declarations(result, receipt)
    optional = {"projected_rank", "trace", "invariants", "continuation", "conditional_recurrence", "fair_reach", "excluded_successor"}
    if set(receipt) - optional != {"request", "statement"}:
        raise AssertionError(("no receipt", result))
    assert re.fullmatch(r"[0-9a-f]{64}", str(receipt["request"])), ("no request digest", result)
    assert receipt["statement"] == name, ("another statement", result)
    return receipt["request"]


def lists(value: object, keys: set[str]) -> bool:
    return isinstance(value, dict) and set(value) == keys and all(isinstance(v, list) for v in value.values())


def spec_rank(value: object) -> bool:
    """One unbound goal and request. Only a sibling response permits a second rank."""
    def name(x: object) -> bool:
        return isinstance(x, str) and bool(x)

    def single(x: object) -> bool:
        return (isinstance(x, dict) and set(x) == {"position", "index"}
                and count(x["position"]) and count(x["index"]) and x["index"] == 0)

    if not isinstance(value, dict) or set(value) != {
        "digest", "request", "spec", "map", "fairness", "goal", "rankings", "index", "rank", "helper", "property"
    }:
        return False
    if not (single(value["request"]) and single(value["goal"])
            and all(count(value[k]) for k in ("fairness", "rankings", "index"))
            and all(name(value[k]) for k in ("rank", "helper", "digest"))
            and all(isinstance(value[k], list) and value[k] and all(map(name, value[k])) for k in ("spec", "map"))):
        return False
    match value["property"]:
        case None:
            return value["index"] == 0
        case [position, [index, prop]]:
            return count(position) and count(index) and name(prop) and {index, value["index"]} == {0, 1}
        case _:
            return False


def specialization(value: object) -> bool:
    """Generic copies or idle declarations, or the callback-only suffix of Specialize.Gen.made."""
    if lists(value, {"copies", "idle"}):
        return bool(value["copies"] or value["idle"])
    if not lists(value, {"copies", "idle", "generated"}) or value["copies"] or value["idle"]:
        return False
    names = value["generated"]
    types = sum(isinstance(name, str) and name.startswith("Fn?") for name in names)
    return types > 0 and names == ([f"Fn?{i}" for i in range(types)] +
                                   [f"apply?{i}" for i in range(types)] +
                                   [f"fold?{i}" for i in range(len(names) - 2 * types)])


TRACE_KEYS = ("hidden", "inputs", "environment", "log")


def trace_declarations(result: dict, receipt: dict) -> None:
    """The same declaration-only binding accompanies both copies of the result."""
    trace = result.get("trace")
    if (not isinstance(trace, dict) or set(trace) != {*TRACE_KEYS, "owners", "evidence"}
            or trace["evidence"] != "declaration only" or trace["hidden"] != result.get("hidden")
            or json.dumps(receipt.get("trace"), sort_keys=True) != json.dumps(trace, sort_keys=True)
            or {"imports", "handlers", "generics", "inductive", "continuation", "progress",
                "conditional_recurrence", "spec_rank"} & result.keys()
            or stateless(result) or any(k in TRACE_KEYS for k, _ in result.get("scope", {}).get("omitted", []))):
        raise AssertionError(result)
    positions = set()
    for key in TRACE_KEYS:
        xs = trace[key]
        if xs is None:
            continue
        if (not isinstance(xs, dict) or set(xs) != {"position", "names"} or not count(xs["position"])
                or xs["position"] in positions or not isinstance(xs["names"], list)
                or not all(isinstance(n, str) and n for n in xs["names"])
                or len(set(xs["names"])) != len(xs["names"]) or (key == "log" and len(xs["names"]) != 1)):
            raise AssertionError((key, xs))
        positions.add(xs["position"])
    if not positions or (trace["environment"] is not None and trace["inputs"] is None):
        raise AssertionError(trace)
    owners = trace["owners"]
    if (not isinstance(owners, list) or not all(isinstance(pair, list) and len(pair) == 2
            and isinstance(pair[0], str) and pair[0] and pair[1] in ("test", "environment", "system")
            for pair in owners) or len(dict(owners)) != len(owners)):
        raise AssertionError(trace)


# Every part that a claim with states can have beside them, and what it looks like. An empty one says nothing.
PARTS = {
    "projected_rank": lambda v: isinstance(v, dict),
    "trace": lambda v: isinstance(v, dict),
    "fair_reach": lambda v: isinstance(v, dict),
    "excluded_successor": lambda v: isinstance(v, dict),
    "conditional_recurrence": lambda v: isinstance(v, dict),
    "continuation": lambda v: isinstance(v, list) and bool(v),
    "inductive": lambda v: isinstance(v, dict) and set(v) == {"position", "names"}
    and count(v["position"]) and isinstance(v["names"], list) and bool(v["names"])
    and all(isinstance(name, str) and name for name in v["names"]),
    "hidden": lambda v: isinstance(v, dict),
    "step_properties": lambda v: isinstance(v, dict) and set(v) == {"position", "names"}
    and count(v["position"]) and isinstance(v["names"], list),
    "refinements": lambda v: isinstance(v, list) and bool(v),
    "temporal": lambda v: isinstance(v, dict),
    "past": lambda v: isinstance(v, dict),
    "branching": lambda v: isinstance(v, dict),
    "chances": lambda v: isinstance(v, dict),
    "confined": lambda v: isinstance(v, dict),
    "fair": lambda v: isinstance(v, dict),
    "behavior": lambda v: isinstance(v, dict),
    "spec_rank": spec_rank,
    "progress": lambda v: isinstance(v, dict),
    "handlers": lambda v: isinstance(v, list) and bool(v)
    and all(isinstance(h, dict) and set(h) == {"effect", "handler", "position"} for h in v),
    "generics": specialization,
    "imports": lambda v: lists(v, {"copies", "items", "origins"}) and bool(v["items"]),
    "symmetry": lambda v: isinstance(v, dict) and {"position", "type"} <= set(v) <= {"position", "type", "states"},
    "ranking": lambda v: isinstance(v, dict)
    and set(v) == {"fairness", "helper", "index", "position", "properties", "property"},
}

# `Statement.shape` in Report.lean: of each group a claim has one part at least, and beside those only the others.
SHAPES = {
    "FairReachStatementV11.Claim": ([["fair_reach"]], []),
    "ExcludedStatementV11.Claim": ([["excluded_successor"]], []),
    "RecurrenceStatementV11.Claim": ([["conditional_recurrence"], ["confined"]], []),
    "SourceStatementV11.Claim": ([], []),
    "StepStatementV11.Claim": ([["step_properties"]], []),
    "RefineStatementV11.Claim": ([["refinements"]], ["step_properties"]),
    "TemporalStatementV11.Claim": ([["temporal"]], ["step_properties", "refinements"]),
    "PastStatementV11.Claim": ([["past"]], ["step_properties", "refinements"]),
    "BranchStatementV11.Claim": ([["branching"]], ["step_properties", "refinements"]),
    "ProbStatementV11.Claim": ([["chances"]], ["step_properties", "refinements"]),
    "ConfinedStatementV11.Claim": ([["confined"]], ["step_properties", "refinements"]),
    "FairRefineStatementV11.Claim": ([["fair"], ["refinements"]], ["step_properties", "temporal"]),
    "BehaviorStatementV11.Claim": ([["behavior"]], ["step_properties", "refinements"]),
    "ComposeStatementV11.Claim": ([["handlers", "generics"]], ["step_properties", "refinements"]),
    "ComposeStatementV11.ImportClaim": ([["imports"]], ["handlers", "generics", "step_properties", "refinements"]),
    "PlacedBehaviorStatementV11.Claim": (
        [["behavior"], ["handlers", "generics", "imports"]], ["step_properties", "refinements"]),
    "OrbitStatementV11.Claim": ([["symmetry"]], []),
    "RankingStatementV11.Claim": ([["ranking"]], []),
    "SpecRankStatementV11.Claim": ([["spec_rank"]], []),
    "ProgressStatementV11.Claim": ([["progress"]], ["step_properties"]),
}


def parts(result: dict) -> None:
    """The statement of a claim with states, and that it has the parts of that statement and no other."""
    receipt = result.get("receipt")
    named = receipt.get("statement") if isinstance(receipt, dict) else None
    assert named in SHAPES, ("no statement", result)
    request = statement(result, named)
    groups, others = SHAPES[named]
    present = result.keys() & PARTS.keys()
    assert all(present & set(group) for group in groups), ("a part of the statement is missing", result)
    if "projected_rank" in present:
        projected_rank(result, receipt)
        others = [*others, "projected_rank"]
    if "conditional_recurrence" in present:
        assert result["engine"] == "finite" and result["status"] in ("verified-full-constrained", "verified-projected"), result
        assert not present & {"inductive", "hidden"}, result
        proof = result["conditional_recurrence"]
        assert isinstance(proof, dict) and set(proof) == {"condition", "premise", "position", "index"}, result
        assert proof["condition"] == "each-guard-eventually-always" and proof["premise"] in ("unknown", "witnessed", "impossible"), result
        assert count(proof["position"]) and count(proof["index"]), result
        entries = result["confined"]["properties"]
        assert all(isinstance(e, dict) and type(e.get("open")) is bool and count(e.get("position"))
                   and count(e.get("index")) for e in entries), result
        assert [e for e in entries if not e["open"]] == [
            dict(position=proof["position"], index=proof["index"], standing=dict(selected=["live"]), open=False)], result
    if "continuation" in present:
        assert named in {"SourceStatementV11.Claim", "StepStatementV11.Claim", "RefineStatementV11.Claim"}, result
        assert result["engine"] == "finite" and result["status"] in ("verified-full", "verified-projected"), result
        assert not present & {"inductive", "hidden"}, result
        assert all(e["standing"] == "selected" for e in result.get("refinements", [])), result
        binding = receipt["continuation"]
        assert isinstance(binding, dict) and set(binding) == {"digest", "files"}, binding
        assert isinstance(binding["digest"], str) and re.fullmatch(r"[0-9a-f]{64}", binding["digest"]), binding
        files = binding["files"]
        assert isinstance(files, list) and files and all(isinstance(path, str) for path in files), binding
        assert len(set(files)) == len(files), binding
        others = [*others, "continuation"]
    if "inductive" in present:
        assert not ({"imports", "handlers", "generics"} & present), result
        assert all(name != "inductive" for name, _ in result.get("scope", {}).get("omitted", [])), result
        others = [*others, "inductive"]
    if "trace" in present:
        others = [*others, "trace", "hidden"]
    assert present <= {*others, *(part for group in groups for part in group)}, ("a part that it cannot have", result)
    assert all(PARTS[name](result[name]) for name in present), ("a part that says nothing", result)
    for name in present & {"temporal", "past", "branching", "chances", "confined", "fair", "behavior"}:
        assert result[name].get("request") == request, ("evidence of another request", result)


def count(value: object) -> bool:
    return type(value) is int and value >= 0


# How a claim with states can fail: what is named beside the way, if anything, and the part of the claim that has to
# carry it. A state needs the trace alone. A clause needs its request and a loop.
FAILURES = {
    "deadlock": (None, None),
    "stepFault": (None, None),
    "predicateFalse": ({"slot"}, None),
    "predicateFault": ({"slot"}, None),
    "stepPropertyFalse": ({"slot"}, "step_properties"),
    "stepPropertyFault": ({"slot"}, "step_properties"),
    "refinementStart": ({"position", "index"}, "refinements"),
    "refinementStep": ({"position", "index"}, "refinements"),
    "propertyFalse": ({"position", "index"}, "temporal"),
    "fairnessFalse": ({"position", "index", "clause"}, "refinements"),
}


def way(failure: object) -> str:
    """The one way in which this says that a claim fails. Two ways at once are none."""
    if isinstance(failure, str):
        assert failure in FAILURES and FAILURES[failure][0] is None, ("no such failure", failure)
        return failure
    assert isinstance(failure, dict) and len(failure) == 1, ("not one failure", failure)
    (name, value), = failure.items()
    keys = FAILURES.get(name, (None, None))[0]
    assert keys and isinstance(value, dict) and set(value) == keys and all(map(count, value.values())), (
        "no such failure", failure)
    return name


def history(result: dict) -> None:
    """The one symbolic PastStatement route. Spock has already compared every property."""
    assert result["engine"] == "induction", result
    request = statement(result, "PastStatementV11.Claim")
    assert result["status"] == "verified-full" and result["receipt"].get("invariants") == "proposed", result
    assert not {"engine_comparison", "scope", "refinements"} & result.keys(), result
    assert "step_properties" not in result or result["step_properties"]["names"] == [], result
    past = result["past"]
    assert isinstance(request, str) and set(past) == {"request", "properties"} and past["request"] == request, result
    entries = past["properties"]
    assert isinstance(entries, list) and entries, result
    for i, entry in enumerate(entries):
        assert set(entry) == {"position", "index", "open", "asks", "standing"}, result
        assert entry["open"] is False and entry["asks"] == "past" and readable(entry), result
        assert isinstance(entry["standing"]["unsupported"], str), result
        assert count(entry["index"]) and entry["index"] == i, result
        assert count(entry["position"]) and entry["position"] == entries[0]["position"], result


def fair_reach(result: dict) -> None:
    """One checked existential. A trap proof refutes the first start, with no failing lasso."""
    statement(result, "FairReachStatementV11.Claim")
    assert result.keys() & PARTS.keys() == {"fair_reach"} and result["engine"] == "induction", result
    assert not {"omissions", "engine_comparison"} & result.keys(), result
    proof = result["fair_reach"]
    assert isinstance(proof, dict) and set(proof) == {"property", "bound", "strong", "settings", "holds"}, result
    at, bound, strong, settings = (proof[k] for k in ("property", "bound", "strong", "settings"))
    assert isinstance(at, dict) and set(at) == {"position", "index"} and all(map(count, at.values())) and at["index"] == 0, result
    assert bound == "unbounded" or (isinstance(bound, dict) and set(bound) == {"within"}
                                    and count(bound["within"]) and bound["within"] < 2**32), result
    assert isinstance(strong, list) and all(type(s) is bool for s in strong), result
    assert isinstance(settings, list) and all(isinstance(s, list) and len(s) == 2 and count(s[1]) for s in settings), result
    slots = dict(settings)
    assert len(slots) == len(settings) and set(slots) <= {"properties", "fairness", "expect"}, result
    assert list(slots.values()) == sorted(set(slots.values())) and slots["properties"] == at["position"], result
    assert not strong or "fairness" in slots, result
    left = [s for s in settings if s[0] == "expect"]
    holds = proof["holds"]
    assert type(holds) is bool and result["status"] == (
        "refuted" if not holds else "verified-projected" if left else "verified-full"), result
    if left or not holds:
        assert result["scope"] == dict(omitted=left, constraints=[], pending=[]), result
        assert all(count(s[1]) for s in result["scope"]["omitted"]), result
    if holds:
        assert not {"failure", "states"} & result.keys(), result
    else:
        assert count(result["states"]) and result["states"] == 1, result
        assert way(result["failure"]) == "propertyFalse" and property_failure(result) == at, result


def excluded_successor(result: dict) -> None:
    assert set(result) == {"status", "engine", "semantics", "states", "scope", "failure",
                           "receipt", "excluded_successor"}, result
    assert result["status"] == "refuted-at-excluded-successor" and result["engine"] == "finite", result
    proof = result["excluded_successor"]
    assert isinstance(proof, dict) and set(proof) == {"constraints", "invariant", "trace"}, result
    slots, trace = proof["constraints"], proof["trace"]
    assert isinstance(slots, list) and slots and all(
        isinstance(s, list) and len(s) == 2 and s[0] in ("constraints", "step_constraints") and count(s[1])
        for s in slots), result
    assert slots == sorted(slots, key=lambda s: s[1]), result
    assert count(proof["invariant"]) and count(result["states"]), result
    assert isinstance(trace, list) and 2 <= len(trace) == result["states"] and all(isinstance(s, dict) for s in trace), result
    assert json.dumps(result["scope"], sort_keys=True) == json.dumps(
        dict(constraints=slots, omitted=[], pending=[]), sort_keys=True), result
    assert json.dumps(result["failure"], sort_keys=True) == json.dumps(
        dict(excludedInvariant=dict(index=proof["invariant"])), sort_keys=True), result
    statement(result, "ExcludedStatementV11.Claim")


def evidenced(result: dict) -> None:
    """Hold the status of a claim and what it says fails to the parts that carry that. Anything else is rejected."""
    status = result["status"]
    if "fair_reach" in result:
        fair_reach(result)
        return
    if status == "refuted-at-excluded-successor" or "excluded_successor" in result:
        excluded_successor(result)
        return
    if "past" in result and result["engine"] != "finite":
        history(result)
    blocks = [result[n] for n in ("temporal", "past", "branching", "chances", "confined", "behavior") if n in result]
    evidence = any({"lasso", "failing", "trace"} & block.keys() for block in blocks)
    if "fair" in result and isinstance(result["fair"], dict):
        assert not {"trace", "failing"} & result["fair"].keys(), result
        if "lasso" in result["fair"]:
            assert status == "refuted" and way(result.get("failure")) == "fairnessFalse", result
    if "temporal" in result:
        assert result["engine"] == "finite", ("temporal replay requires finite evidence", result)
    if "spec_rank" in result:
        assert status == "verified-full-constrained" and result["engine"] == "induction", result
        assert PARTS["spec_rank"](result["spec_rank"]), result
        assert result["spec_rank"]["digest"] == statement(result, "SpecRankStatementV11.Claim"), result
        assert PARTS["inductive"](result.get("inductive")) and result["receipt"].get("invariants") == "declared", result
        assert result.keys() & PARTS.keys() == {"inductive", "spec_rank"}, result
        scope = result["scope"]
        assert scope["constraints"] and not scope["omitted"] and not scope["pending"], result
    if "progress" in result:
        progress(result)
    if status == "assumptions-refuted":
        failure = result.get("failure")
        assert isinstance(failure, dict) and len(failure) == 1 and set(failure) <= {"false", "undefined"}, result
        assert all(count(at) and at < len(result["assumptions"]) for at in failure.values()), ("not assumed", result)
        return
    if status != "refuted":
        assert status in (*VERIFIED, "assumptions-checked") and "failure" not in result, ("no verdict", result)
        assert not evidence, ("a loop that fails nothing", result)
        return
    name = way(result.get("failure"))
    assert result["engine"] == "finite" and count(result.get("states")) and result["states"] > 0, (
        "a refutation without a replayed trace", result)
    part = FAILURES[name][1]
    if part == "step_properties":
        steps = result.get(part)
        assert isinstance(steps, dict) and result["failure"][name]["slot"] < len(steps.get("names", [])), (
            "no such step property", result)
    elif part == "refinements":
        # `requests` holds the one that it names to its evidence.
        assert result.get(part), ("no requests", result)
    if name == "fairnessFalse":
        clause_refutation(result)
        return
    if name != "propertyFalse":
        assert not evidence, ("a loop that fails nothing", result)
        return
    assert len(blocks) == 1 and isinstance(blocks[0], dict), ("no properties", result)
    entries, lasso = blocks[0].get("properties"), blocks[0].get("lasso")
    assert isinstance(entries, list), ("no properties", result)
    decided = [e for e in entries if e.get("open") is False]
    assert [dict(position=e.get("position"), index=e.get("index")) for e in decided] == [result["failure"][name]] and (
        readable(decided[0], "confined" in result)), ("the failure is of no property", result)
    if {"branching", "chances"} & result.keys():
        assert lasso is None and shown(result), ("no failure", result)
        return
    trace = blocks[0].get("trace")
    if "confined" in result and trace is not None:
        # A state or a step that breaks it. What a behavior has to do has no such end.
        assert lasso is None and isinstance(trace, list) and len(trace) == result["states"], ("no trace", result)
        assert decided[0]["standing"]["selected"] != ["live"], ("a trace says nothing of a behavior", result)
        return
    assert trace is None, ("a trace within no constraints", result)
    loop_shape(lasso, result)


def loop_shape(lasso: object, result: dict) -> None:
    assert isinstance(lasso, dict) and set(lasso) == {"back", "states"}, ("no loop", result)
    assert lasso["back"] is None or count(lasso["back"]) and lasso["back"] < result["states"], ("no loop", result)
    assert isinstance(lasso["states"], list) and len(lasso["states"]) == result["states"], ("no loop", result)
    # V11Witness.stateType selects a named data type. An atom or a
    # nullary variant is encoded by its name, other states by objects.
    assert all(isinstance(s, dict) or isinstance(s, str) and s for s in lasso["states"]), ("bad loop state", result)


def shown(result: dict) -> tuple[str, list]:
    """What a claim says shows that a property of branching time fails, and its states: a start, a path or a run. Of one about
    chances it is a start. The proof lists every state of the model, so these are not the ones that the claim counts."""
    failing = about_properties(result).get("failing")
    assert isinstance(failing, dict) and len(failing) == 1, ("no failure", result)
    (kind, value), = failing.items()
    assert kind in (("start",) if "chances" in result else ("start", "path", "run")), ("no failure", result)
    if kind == "run":
        assert isinstance(value, dict) and set(value) == {"back", "states"}, ("no run", result)
    states = value["states"] if kind == "run" else [value] if kind == "start" else value
    assert isinstance(states, list) and states and all(isinstance(state, dict) for state in states), ("no states", result)
    back = value["back"] if kind == "run" else None
    assert back is None or count(back) and back < len(states), ("no run", result)
    return kind, states


def cold(key: Key) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        row = invoke(key, home, "cold")
        assert not list(home.rglob("verified.json"))
        return row


def batch(name: str, keys: Iterable[Key], run: Callable[[Key], dict], workers: int) -> None:
    with ThreadPoolExecutor(limited(workers)) as pool, (OUT / (name + ".jsonl")).open("x") as stream:
        for row in pool.map(run, keys):
            print(json.dumps(row), file=stream, flush=True)


def settings(text: str) -> tuple[list[list], list[list]]:
    """Read `properties@4,refines@3:target:map`. The ledgers list refinements last, and the CLI
    lists every setting once by position, with the paths of each request in `pending`."""
    omitted, pending = set(), []
    for item in text.split(",") if text != "-" else []:
        setting, _, paths = item.partition(":")
        name, pos = setting.split("@")
        omitted.add((int(pos), name))
        if name == "refines":
            target, mapping = re.split(r"(?<!:):(?!:)", paths)
            pending.append([int(pos), target.split("::"), mapping.split("::")])
    return [[name, pos] for pos, name in sorted(omitted)], pending


def expected(key: Key, row: dict[str, str] | None = None) -> dict | None:
    """What the proof ledger concludes: status, omitted settings, constraints, failure, states. `row` is the one of
    a ledger that is being written, in place of the one that is there."""
    if row is None:
        row = CURRENT.get(key)
    if row is None or row["outcome"] not in ("safe", "violation"):
        return None
    failure = None
    if row["outcome"] == "violation":
        kind, _, slot = row["failure"].partition(":")
        assert kind == "false", row
        failure = {"predicateFalse": {"slot": int(slot)}}
    omitted, pending = settings(row["exclusions"])
    found = dict(scope=row["scope"], omitted=omitted, constraints=settings(row["constraints"])[0], pending=pending)
    full = "verified-full-constrained" if found["constraints"] else "verified-full"
    status = "refuted" if failure else full if found["scope"] == "full" else "verified-projected"
    # A symbolic proof counts no states, so there may be only a bound, or none.
    return dict(found, status=status, failure=failure, states=int(row["states"]) if row["states"].isdigit() else None)


def step_failure(result: dict) -> tuple[str, int] | None:
    """The kind and the slot of a failing step. No proof ledger has one: their proofs are about states."""
    for kind, value in (result.get("failure") or {}).items() if isinstance(result.get("failure"), dict) else ():
        if kind in ("stepPropertyFalse", "stepPropertyFault"):
            return kind, value["slot"]
    return None


def map_failure(result: dict) -> tuple[str, dict] | None:
    """How a request of `refines` fails, and its occurrence. No proof ledger has one either."""
    for kind, value in (result.get("failure") or {}).items() if isinstance(result.get("failure"), dict) else ():
        if kind in ("refinementStart", "refinementStep"):
            return kind, value
    return None


def property_failure(result: dict) -> dict | None:
    """The occurrence of a property that fails. No proof ledger judges any."""
    failure = result.get("failure")
    return failure.get("propertyFalse") if isinstance(failure, dict) else None


def about_properties(result: dict) -> dict:
    """The block of a claim that decides a property: `temporal`, `past` if it decides one of the past or a deadline,
    `branching` if it decides one of branching time, `chances` if it decides one about chances, `confined` in a model with constraints, or `behavior` if one reading
    of the fairness decides the properties and the requests."""
    return next(result[name] for name in ("behavior", "branching", "chances", "past", "confined", "temporal")
                if name in result)


# What a property about chances asks.
CHANCES = ("almost-surely", "positively-all", "positively-exists")


def readable(entry: dict, within: bool = False) -> bool:
    """Whether a decided property is one that its reader judges. The ones of the past and of deadlines, of branching time and
    of chances take what the oldest one has no meaning for. The one of models with constraints, `within`, says what each part
    of the property is about."""
    asks, standing = entry.get("asks"), entry["standing"]
    if within:
        parts = standing.get("selected") if isinstance(standing, dict) and len(standing) == 1 else None
        return isinstance(parts, list) and bool(parts) and set(parts) <= {"initial", "invariant", "step", "live"}
    if asks is None:
        return standing == "selected"
    timed = isinstance(asks, dict) and set(asks) == {"within"} and type(asks["within"]) is int
    return (asks in ("past", "branching", *CHANCES) or timed) and isinstance(standing, dict) and set(standing) == {"unsupported"}


def temporal(want: dict, result: dict) -> dict:
    """The same for a claim that decides a property. Both settings are open as long as one property is, and the
    fairness as long as a request is or a clause of it is without an instance, too."""
    said = about_properties(result)
    newer = {"past", "branching", "chances", "confined"} & result.keys()
    if newer:
        assert len(newer) == 1, result
        assert not {"temporal", "behavior", "fair"} & result.keys(), result
        if result["engine"] != "finite":
            # History induction is the sole exception. `evidenced` checks its receipt.
            assert newer == {"past"} and result["engine"] == "induction", result
            assert not want["constraints"] and not want["pending"], (want, result)
            assert [name for name, _ in want["omitted"]] == ["properties"], (want, result)
    assert "confined" not in result or want["constraints"], ("no constraints", want, result)
    entries, failed = said["properties"], property_failure(result)
    position = next(pos for name, pos in want["omitted"] if name == "properties")
    assert [(e["position"], e["index"]) for e in entries] == [(position, i) for i in range(len(entries))], (want, result)
    decided = [e for e in entries if not e["open"]]
    assert decided and all(readable(e, "confined" in result) for e in decided), result
    assert "past" not in result or all(e["asks"] != "branching" for e in decided), result
    assert "past" not in result or any(e["asks"] is not None for e in decided), result
    assert "branching" not in result or any(e["asks"] == "branching" for e in decided), result
    # A model with a property about chances has no other kind, and no other claim decides one.
    assert all(("chances" in result) == (e.get("asks") in CHANCES) for e in entries if "chances" in result or e.get("asks")), result
    assert (failed is None) == (result["status"] != "refuted") == (not {"lasso", "failing", "trace"} & said.keys()), result
    if failed is not None:
        assert [dict(position=e["position"], index=e["index"]) for e in decided] == [failed], result
        if {"branching", "chances"} & result.keys():
            shown(result)
            assert result["states"] == want["states"], (want, result)
        else:
            assert len(said["trace"] if "trace" in said else said["lasso"]["states"]) == result["states"], result
    unread = want["pending"] or said.get("vacant")
    closed = set() if len(decided) < len(entries) else {"properties"} if unread else {"properties", "fairness"}
    return dict(want, omitted=[entry for entry in want["omitted"] if entry[0] not in closed])


def reduced(want: dict, result: dict) -> dict:
    """The same for a claim that covers the symmetry. It counts the states of the whole graph, as the ledger does, and
    a counterexample counts none."""
    symmetry = result["symmetry"]
    assert result["engine"] == "finite" and not NOT_WITH_SYMMETRY & result.keys(), result
    assert ["symmetry", symmetry["position"]] in want["omitted"], (want, result)
    assert ("states" in symmetry) == (result["status"] != "refuted"), result
    assert symmetry.get("states", want["states"]) == want["states"], (want, result)
    return dict(want, omitted=[entry for entry in want["omitted"] if entry[0] != "symmetry"])


# Such a claim is about the states alone.
NOT_WITH_SYMMETRY = {"step_properties", "refinements", "temporal", "past", "branching", "chances", "confined", "fair", "behavior",
                     "ranking"}


def progress(result: dict) -> None:
    """The ordinary proof discharges every property and fairness clause together."""
    request = statement(result, "ProgressStatementV11.Claim")
    assert isinstance(request, str) and result["engine"] == "induction", result
    assert not {"inductive", "hidden", "omissions"} & result.keys(), result
    proof = result["progress"]
    assert isinstance(proof, dict) and set(proof) == {"request", "properties", "strong"}, result
    assert proof["request"] == request and count(proof["properties"]) and proof["properties"] > 0, result
    strong = proof["strong"]
    assert isinstance(strong, list) and strong and all(type(s) is bool for s in strong), result
    origin = result["receipt"].get("invariants")
    assert result["status"] == "verified-full" and origin in ("proposed", "declared"), result


def ranked(want: dict, result: dict) -> dict:
    """The same for a claim about one ranking. It covers the fairness that it uses, and is never full. The ledger does
    not say how many properties and rankings a model has. Whether another one stays open is what the binary compared."""
    ranking = result["ranking"]
    assert (result["status"], result["engine"]) == ("verified-projected", "induction"), result
    assert not (NOT_WITH_SYMMETRY - {"ranking"}) & result.keys(), result
    for name, at in (("fairness", "fairness"), ("properties", "properties"), ("rankings", "position")):
        assert [name, ranking[at]] in want["omitted"], (want, result)
    closed = {"fairness"} | {"properties", "rankings"} - {name for name, _ in result["scope"]["omitted"]}
    want = dict(want, omitted=[entry for entry in want["omitted"] if entry[0] not in closed])
    assert want["omitted"], ("a full claim about a ranking", result)
    return want


def clause_refutation(result: dict) -> None:
    """A replayed lasso decides one fair request and no property. The clause indexes expanded instances."""
    at = result["failure"]["fairnessFalse"]
    entries = result["refinements"]
    assert isinstance(entries, list) and all(isinstance(e, dict) and
        {"position", "index", "spec", "map", "open", "standing"} <= e.keys() for e in entries), result
    block = fair_evidence(result, clause=True)
    assert not {"temporal", "past", "branching", "chances", "confined"} & result.keys(), result
    assert not {"failing", "trace"} & block.keys(), result
    assert all(e["open"] for e in block.get("properties", [])), result
    assert at["index"] < len(entries), result
    pending = [[e["position"], e["spec"], e["map"]] for e in entries if e["open"]]
    scope = result.get("scope")
    assert isinstance(scope, dict) and scope.get("pending") == pending, result
    assert [pos for name, pos in scope["omitted"] if name == "refines"] == ([at["position"]] if pending else []), result
    for i, (entry, asked) in enumerate(zip(entries, block["requests"], strict=True)):
        for item in (entry, asked):
            assert count(item["index"]) and item["index"] == i, result
            assert count(item["position"]) and item["position"] == at["position"], result
            assert item["open"] is (i != at["index"]), result
    assert entries[at["index"]]["standing"] == "fair", result
    standing = block["requests"][at["index"]].get("standing")
    assert isinstance(standing, dict) and set(standing) == {"selected"}, result
    goals = standing["selected"]
    assert isinstance(goals, list) and at["clause"] < len(goals), result
    for goal in goals:
        assert isinstance(goal, dict) and set(goal) == {"position", "index", "strong", "names", "values"}, result
        assert count(goal["position"]) and count(goal["index"]) and type(goal["strong"]) is bool, result
        assert isinstance(goal["names"], list) and isinstance(goal["values"], list), result
        assert len(goal["names"]) == len(goal["values"]) and all(isinstance(n, str) and n for n in goal["names"]), result
    loop = block.get("lasso")
    loop_shape(loop, result)
    # A final-state stutter is encoded by null, never by a back edge to the last state.
    assert loop["back"] is None or loop["back"] + 1 < result["states"], result


def fair_evidence(result: dict, *, clause: bool = False) -> dict:
    """The `fair` or `behavior` block of a result. It has to describe exactly the requests of the claim, in the types
    that the CLI prints, and to answer the same request as its properties."""
    assert "behavior" not in result or not {"fair", "temporal"} & result.keys(), ("two readings", result)
    evidence = result.get("behavior", result.get("fair"))
    assert isinstance(evidence, dict), ("no fair block", result)
    assert result["engine"] == "finite", ("a fair block without a replay", result)
    assert clause or "lasso" not in evidence or "behavior" in result and property_failure(result), ("a failing loop", result)
    request, owed = evidence.get("request"), evidence.get("requests")
    assert isinstance(request, str) and re.fullmatch(r"[0-9a-f]{64}", request), ("no request digest", result)
    assert "temporal" not in result or result["temporal"].get("request") == request, ("another request", result)
    assert all(isinstance(evidence.get(name), list) for name in ("fairness", "vacant")), ("no fairness", result)
    assert isinstance(owed, list) and all(isinstance(r, dict) and type(r.get("open")) is bool for r in owed), result
    entries = result.get("refinements", [])
    assert [(r.get("position"), r.get("index"), r["open"]) for r in owed] == [
        (e["position"], e["index"], e["open"]) for e in entries], ("not the requests of the claim", result)
    if "behavior" in result:
        asked = evidence.get("properties")
        assert isinstance(asked, list) and all(type(e.get("open")) is bool for e in asked), ("no properties", result)
        assert not all(e["open"] for e in [*asked, *owed]), ("a reading that decides nothing", result)
    return evidence


def fairly_shown(result: dict, at: int) -> bool:
    """Whether the `fair` or `behavior` block shows the request at `at` as closed. That takes a closure that the kernel
    replayed, and `check.py` gives either only for a claim that the audit passed."""
    if not {"fair", "behavior"} & result.keys():
        return False
    owed = fair_evidence(result)["requests"][at]
    standing = owed.get("standing")
    if owed["open"] or not isinstance(standing, dict) or set(standing) != {"selected"}:
        return False
    clauses = standing["selected"]
    return isinstance(clauses, list) and bool(clauses) and all(isinstance(clause, dict) for clause in clauses)


VERIFIED = ("verified-full", "verified-full-constrained", "verified-projected")
# Ledger parity remains separate from receipt shape. It does not count clause refutations.
OTHER_FAILURES = ("deadlock", "stepFault", "predicateFault", "predicateFalse", "stepPropertyFalse",
                  "stepPropertyFault", "propertyFalse")

# What a request of `refines` needs, by the verdict of the claim on it, its standing and whether it is open. A
# combination that is not here is rejected. `claim` is the claim itself, which `check.py` gives only after the audit;
# `replay` is a closure or a trace that the kernel replayed; `fair` is that and a `fair` block that shows it closed.
EVIDENCE = {
    ("verified", "selected", False): "claim",
    ("verified", "fair", False): "fair",
    ("verified", "fair", True): "claim",
    ("verified", "unsupported", True): "claim",
    ("it fails", "selected", False): "replay",
    ("it fails", "fair", False): "fair",
    ("another fails", "selected", True): "replay",
    ("another fails", "fair", True): "replay",
    ("another fails", "unsupported", True): "replay",
}


def standing_of(entry: dict) -> str | None:
    standing = entry.get("standing")
    if isinstance(standing, dict):
        return "unsupported" if set(standing) == {"unsupported"} else None
    return standing if standing in ("selected", "fair") else None


def requests(result: dict) -> None:
    """Hold the status, the failure and every request of `refines` of a claim to `EVIDENCE`."""
    entries, failed, failure = result.get("refinements"), map_failure(result), result.get("failure")
    if "behavior" in result:
        fair_evidence(result)
    if entries is None:
        assert failed is None and "fair" not in result, ("evidence about requests that the claim lacks", result)
        return
    if result["status"] == "refuted":
        kinds = [failure] if isinstance(failure, str) else list(failure) if isinstance(failure, dict) else []
        assert len(kinds) == 1 and (failed is not None or kinds[0] in OTHER_FAILURES), ("no such failure", result)
    else:
        assert result["status"] in VERIFIED and failure is None, ("no verdict on requests", result)
    if "fair" in result:
        fair_evidence(result)
    named = 0
    for at, e in enumerate(entries):
        verdict = "verified"
        # Each request holds beside a property of branching time or about chances that fails: the proof has every state.
        if result["status"] == "refuted" and not {"branching", "chances"} & result.keys():
            fails = failed is not None and failed[1] == dict(position=e["position"], index=e["index"])
            named += fails
            verdict = "it fails" if fails else "another fails"
        assert type(e.get("open")) is bool, ("open is no boolean", result)
        need = EVIDENCE.get((verdict, standing_of(e), e["open"]))
        shown = {"claim": lambda: True, "replay": lambda: result["engine"] == "finite",
                 "fair": lambda: fairly_shown(result, at), None: lambda: False}[need]
        assert shown(), ("a request without its evidence", verdict, need, e, result)
    assert failed is None or named == 1, ("the failure names no request", result)


def judged(want: dict, result: dict) -> dict:
    """The omissions of the ledger without the requests that the outcome decides. It has every request of the
    source, and all are pending there. `requests` has held each to its evidence."""
    entries = result["refinements"]
    assert [[e["position"], e["spec"], e["map"]] for e in entries] == want["pending"], (want, result)
    assert [e["index"] for e in entries] == list(range(len(entries))), result
    pending = [[e["position"], e["spec"], e["map"]] for e in entries if e["open"]]
    omitted = [entry for entry in want["omitted"] if entry[0] != "refines" or pending]
    return dict(want, omitted=omitted, pending=pending)


def continued(key: Key, want: dict, result: dict) -> dict:
    """Match the driver's binding to this entry, its imports and the complete ordered list of instances.
    The kernel checked one common continuation per reachable state. Only its fairness setting can go."""
    shaped(result)
    receipt = result["receipt"]
    binding = receipt["continuation"]
    assert binding["files"][0] == key[0], binding
    sources = []
    for name in binding["files"]:
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and path.suffix == ".spock", name
        assert path.is_file() and not path.is_symlink(), name
        sources.append([name, sha256(path.read_bytes()).hexdigest()])
    clauses = result["continuation"]
    evidence = [receipt["request"], receipt["statement"], key[1], sources, clauses]
    encoded = json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    assert sha256(encoded).hexdigest() == binding["digest"], ("stale continuation", key)
    assert not want["constraints"] and not any(n in ("properties", "symmetry") for n, _ in want["omitted"]), want
    positions = [pos for n, pos in want["omitted"] if n == "fairness"]
    assert len(positions) == 1, want
    previous = -1
    for clause in clauses:
        assert set(clause) == {"position", "index", "strong", "names", "values"}, clause
        assert count(clause["position"]) and clause["position"] == positions[0], clause
        assert count(clause["index"]) and clause["index"] in (previous, previous + 1), clause
        assert type(clause["strong"]) is bool and isinstance(clause["names"], list), clause
        assert isinstance(clause["values"], list) and len(clause["values"]) == len(clause["names"]), clause
        previous = clause["index"]
    return dict(want, omitted=[entry for entry in want["omitted"] if entry[0] != "fairness"])


def widened(identity: Key, want: dict, result: dict) -> dict:
    """The ledger's conclusion for a claim that checks inductive predicates, steps or symmetry, judges requests of
    `refines`, decides properties or proves a ranking, which its proofs omit. What is covered is then no omission, and a
    step, a request or a property may fail although every state is safe. Nothing else changes."""
    if "projected_rank" in result:
        shaped(result)
        if (result["projected_rank"]["selection"]["model"] != identity[1]
                or any(result["scope"][k] != want[k] for k in ("omitted", "constraints", "pending"))):
            raise AssertionError(("projected ranking changes scope", identity, result))
        return want
    steps = result.get("step_properties")
    if steps is None and not {"inductive", "trace", "refinements", "temporal", "past", "branching", "chances", "confined", "behavior", "symmetry",
                              "ranking", "spec_rank", "progress", "continuation", "fair_reach"} & result.keys():
        return want
    if "fair_reach" in result:
        assert not want["pending"] and not want["constraints"] and not want["failure"], (want, result)
        assert result["fair_reach"]["settings"] == want["omitted"], (want, result)
        want = dict(want, omitted=[s for s in want["omitted"] if s[0] == "expect"])
    if "continuation" in result:
        want = continued(identity, want, result)
    # Compare model scope with the original ledger. Only the exact declaration
    # slots move out of omitted. This gives no credit for executing a trace.
    if "trace" in result:
        for key in TRACE_KEYS:
            if (listed := result["trace"][key]) is not None:
                setting = [key, listed["position"]]
                if setting not in want["omitted"]:
                    raise AssertionError((want, result))
                want = dict(want, omitted=[entry for entry in want["omitted"] if entry != setting])
    for key in ("inductive", "step_properties"):
        if key not in result:
            continue
        setting = [key, result[key]["position"]]
        assert setting in want["omitted"], (want, result)
        want = dict(want, omitted=[entry for entry in want["omitted"] if entry != setting])
    if "refinements" in result:
        want = judged(want, result)
    if {"temporal", "past", "branching", "chances", "confined"} & result.keys() or any(not e["open"] for e in result.get("behavior", {}).get("properties", [])):
        want = temporal(want, result)
    if "symmetry" in result:
        want = reduced(want, result)
    if "ranking" in result:
        want = ranked(want, result)
    if "spec_rank" in result:
        proof = result["spec_rank"]
        pos = proof["request"]["position"]
        covered = [["fairness", proof["fairness"]], ["refines", pos], ["rankings", proof["rankings"]]]
        if proof["property"] is not None:
            covered.append(["properties", proof["property"][0]])
        assert sorted(want["omitted"]) == sorted(covered), (want, result)
        # ModuleScope qualifies imported symbols by source file. Local spec names stay bare.
        *module, target = proof["spec"]
        if module:
            entry = Path(identity[0])
            root = next((p for p in entry.parents if p.name == "spec"), entry.parent)
            assert all(part.isidentifier() for part in module), proof
            source = root.joinpath(*module).with_suffix(".spock")
            target = f"{source}#{target}"
        assert want["pending"] == [[pos, [target], proof["map"]]], (want, result)
        assert want["constraints"] and want["constraints"] == result["scope"]["constraints"], (want, result)
        want = dict(want, omitted=[], pending=[])
    if "progress" in result:
        assert not want["pending"] and not want["constraints"], (want, result)
        assert sorted(k for k, _ in want["omitted"]) == ["fairness", "properties"], (want, result)
        want = dict(want, omitted=[])
    # `FairRefineStatementV11.covers`: the fairness is no omission once a fair request holds, every request and
    # property is decided, and no clause of it is without an instance.
    if (result["status"] != "refuted"
            and any(e["standing"] == "fair" and not e["open"] for e in result.get("refinements", []))
            and not want["pending"] and fair_evidence(result)["vacant"] == []
            and all(name != "properties" for name, _ in want["omitted"])):
        want = dict(want, omitted=[entry for entry in want["omitted"] if entry[0] != "fairness"])
    full = "verified-full-constrained" if want["constraints"] else "verified-full"
    status = "refuted" if want["failure"] else "verified-projected" if want["omitted"] else full
    want = dict(want, status=status)
    if (step_failure(result) or map_failure(result) or property_failure(result)) and not want["failure"]:
        want.update(status="refuted", failure=result["failure"], states=result["states"])
    return want


def stateless(result: dict) -> bool:
    return result["status"].startswith("assumptions-")


def refused(result: dict) -> bool:
    return result["status"] == "unverified" and result["reason"].startswith("engine refused: ")


def parity(key: Key, result: dict, row: dict[str, str] | None = None) -> None:
    """A conclusion must be the ledger's conclusion. Where it has none, `stock` still judges it."""
    if result["status"] == "unverified":
        return
    evidenced(result)
    requests(result)
    want = expected(key, row)
    if "continuation" in result or "continuation" in (result.get("receipt") or {}):
        assert want and "continuation" in result, ("no standalone fairness setting", key)
    if not want:
        return
    want = widened(key, want, result)
    assert result["status"] == want["status"], (key, want, result)
    if want["failure"]:
        assert (result["failure"], result["states"]) == (want["failure"], want["states"]), (key, result)
    scope = result.get("scope", {"omitted": [], "constraints": [], "pending": []})
    assert scope == {name: want[name] for name in scope}, (key, scope, want)


def stock_step(key: Key, result: dict) -> str:
    """The ordinary check must report the same property, after a trace of the same length. If the property
    faults, its trace ends at the source of the step."""
    kind, slot = step_failure(result)
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = decode_record(proc.stdout)
    outcome, length = answer["outcome"], len(answer["trace"])
    if kind == "stepPropertyFalse":
        same = (outcome["kind"], length) == ("step_property", result["states"])
        same = same and outcome["name"].split("::")[-1] == result["step_properties"]["names"][slot]
    else:
        same = (outcome["kind"], length) == ("error", result["states"] - 1)
    assert same, (key, outcome, length, result)
    return "agrees on the step property"


def stock_map(key: Key, result: dict) -> str:
    """The same for a request of `refines`. The ordinary check names it by its spec and its map, and puts one that
    fails on a step among the step properties and one that fails at a start among the properties."""
    kind, at = map_failure(result)
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = decode_record(proc.stdout)
    outcome, entry = answer["outcome"], result["refinements"][at["index"]]
    spec, mapping = entry["spec"][-1].split("#")[-1], entry["map"][-1]
    form = rf"refines (\S+::)?{re.escape(spec)} via (\S+::)?{re.escape(mapping)}"
    form += ": initial states" if kind == "refinementStart" else ""
    same = (outcome["kind"], len(answer["trace"])) == (
        "property" if kind == "refinementStart" else "step_property", result["states"])
    assert same and re.fullmatch(form, outcome["name"]), (key, outcome, result)
    return "agrees on the refinement"


def stock_property(key: Key, result: dict) -> str:
    """The ordinary check must say that a property fails. A loop must match the claim's lasso, but branching
    runs may differ. If a state is enough, the check may show only the way there and call the property an invariant."""
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = decode_record(proc.stdout)
    kind, length = answer["outcome"]["kind"], len(answer["trace"])
    if "back_to" in answer:
        index = answer["back_to"]
        assert count(index) and index < length, (key, "invalid back_to", index, length)
    if "fair_reach" in result:
        assert kind == "property" and "back_to" not in answer and not answer.get("unchecked"), (key, answer)
        return "agrees on the property"
    if {"branching", "chances"} & result.keys():
        # It shows the shortest way, and only a run has a loop. A start may come with a way to somewhere else.
        way, states = shown(result)
        same = kind in ("property", "invariant") and ("back_to" in answer) <= (way == "run")
        assert same and (way == "start" or length <= len(states)), (key, answer["outcome"], length, result)
        return "agrees on the property"
    lasso = about_properties(result).get("lasso")
    if lasso is None:
        # A start, a state or a step within constraints. The engine shows a shortest way there.
        same = "back_to" not in answer and kind in ("property", "invariant", "step_property") and length <= result["states"]
    elif "back_to" in answer:
        back = length - 1 if lasso["back"] is None else lasso["back"]
        same = (kind, length, answer["back_to"]) == ("property", result["states"], back)
    else:
        same = kind in ("property", "invariant") and length <= result["states"]
    assert same, (key, answer["outcome"], length, answer.get("back_to"), result)
    return "agrees on the property"


def stock_assumptions(key: Key, result: dict) -> str:
    """The ordinary check must say the same of the assumptions, without any trace. It names one that is false, and
    not one that is undefined."""
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=600)
    answer = decode_record(proc.stdout)
    outcome, failure = answer["outcome"], result.get("failure")
    if failure is None:
        same = outcome["kind"] == "ok"
    elif "false" in failure:
        name = result["assumptions"][failure["false"]]["name"]
        same = outcome["kind"] == "assumption" and outcome["name"].split("::")[-1] == name.split("::")[-1]
    else:
        same = (outcome["kind"], outcome.get("cause")) == ("error", "undefined")
    assert same and not answer["trace"], (key, outcome, result)
    return "agrees on the assumptions"


def stock(key: Key, result: dict) -> str:
    """Compare one result with the ordinary check by the same binary."""
    row = dict(entry=key[0], model=key[1], outcome="safe", states="0", exclusions="-")
    if refused(result):
        # The ordinary check must not have searched the model either.
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                              capture_output=True, timeout=60)
        answer = decode_record(proc.stdout)
        if "unbound" in result["reason"]:
            assert "obligations" in answer and "distinct" not in answer, (key, answer)
            return "engine cannot search it, SMT obligations only"
        assert answer["outcome"]["kind"] == "error" and proc.returncode, (key, answer)
        return "engine refuses"
    if stateless(result):
        return stock_assumptions(key, result)
    if result["status"] == "refuted-at-excluded-successor":
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"],
                              cwd=ROOT, capture_output=True, timeout=60)
        answer = decode_record(proc.stdout)
        assert answer["outcome"]["kind"] == "invariant" and proc.returncode, (key, answer)
        assert result["excluded_successor"]["trace"] == [s["state"] for s in answer["trace"]], (key, answer)
        return "agrees on the excluded successor"
    if step_failure(result):
        return stock_step(key, result)
    if map_failure(result):
        return stock_map(key, result)
    if property_failure(result):
        return stock_property(key, result)
    want = expected(key)
    if result["engine"] == "induction" and want:
        if want["states"] is None or want["states"] > SEARCHABLE:
            return "symbolic, too large for the ordinary check"
    omitted = result.get("scope", {"omitted": []})["omitted"]
    row.update(outcome="violation" if result["status"] == "refuted" else "safe",
               exclusions=",".join(f"{name}@{pos}" for name, pos in omitted) or "-")
    if "symmetry" in result:
        # The claim covers it, and counts every renaming of a state. The engine counts one of them.
        row["exclusions"] += f",symmetry@{result['symmetry']['position']}"
    if want:
        row["states"] = str(want["states"])
    else:
        # A safe result does not report its states, so only the verdict can be compared.
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                              capture_output=True, timeout=60)
        answer = decode_record(proc.stdout)
        row["states"] = str(result.get("states") or answer["distinct"])
    verdict, note = judge(row, BINARY)
    assert verdict.startswith("agrees"), (key, verdict, note)
    if not want and result["engine"] == "induction":
        # Agreement with the ordinary check supplies no evidence for the general proof count.
        return f"{verdict}, no ledger verdict (not counted)"
    return verdict if want else f"{verdict}, in no proof ledger"


def not_run() -> set[Key]:
    """Models that a run left out on purpose, listed in OUT/deferred.tsv. They have no result."""
    if not (OUT / "deferred.tsv").exists():
        return set()
    with (OUT / "deferred.tsv").open() as stream:
        keys = {(row["entry"], row["model"]) for row in csv.DictReader(stream, delimiter="\t")}
    assert keys <= ALL.keys() - EXPECTED.keys(), keys
    return keys


def read_run(mode: str, keys: set[Key]) -> dict[Key, dict]:
    rows = [decode_record(line) for line in (OUT / (mode + ".jsonl")).read_text().splitlines()]
    runs = {(r["entry"], r["model"]): r for r in rows}
    assert len(rows) == len(runs) and runs.keys() == keys, mode
    if mode != "other":
        for key, row in runs.items():
            parity(key, row["result"])
        times = sorted(row["ms"] for row in rows)
        print(mode, len(times), "p50/p95 ms", [times[ceil(p * len(times)) - 1] for p in (.50, .95)])
    return runs


COLUMNS = ["entry", "model", "status", "engine", "semantics", "omitted", "constraints", "pending", "steps",
           "failure", "states", "reason", "warm_ms", "cold_ms"]


def cells(key: Key, row: dict, cold_ms: int | str) -> list:
    """The row of corpus.tsv for one result."""
    result = row["result"]
    scope = result.get("scope") or {k: result[k] for k in ("omitted",) if k in result}
    available = result["status"] != "unverified" or bool(scope)
    return [*key, result["status"], result.get("engine", "-"), result.get("semantics", "-"),
            *(json.dumps(scope.get(k, [])) if available else "-" for k in ("omitted", "constraints", "pending")),
            json.dumps(result["step_properties"]) if "step_properties" in result else "-",
            json.dumps(result.get("failure")), result.get("states", "-"), result.get("reason", "-"), row["ms"], cold_ms]


def chosen(names: list[str]) -> list[Key]:
    """Models by `file::model`. A partial run measures none of them cold, so its rows have no cold time."""
    keys = [key for key in ALL if f"{Path(key[0]).stem}::{key[1]}" in names]
    assert names and len(keys) == len(set(names)), keys
    return keys


def compared(keys: list[Key]) -> dict[Key, dict]:
    """The results of a partial run, once each has passed the checks of a full one."""
    pinned()
    runs = read_run("some", set(keys))
    asked = [key for key in keys if runs[key]["result"]["status"] != "unverified" or refused(runs[key]["result"])]
    with ThreadPoolExecutor(limited(6)) as pool:
        verdicts = list(pool.map(lambda key: stock(key, runs[key]["result"]), asked))
    for key, verdict in zip(asked, verdicts):
        runs[key]["ordinary"] = verdict
    print("ordinary check", Counter(verdicts))
    print("compared", len(runs), "models", Counter(r["result"]["status"] for r in runs.values()))
    return runs


def update(runs: dict[Key, dict]) -> None:
    """Replace the rows of these models in the corpus.tsv beside this file. The others stay as the last
    full run left them."""
    ledger_ = check.HERE / "corpus.tsv"
    with ledger_.open() as stream:
        head, *rows = csv.reader(stream, delimiter="\t")
    assert head == COLUMNS and [tuple(row[:2]) for row in rows] == list(ALL)
    with ledger_.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for row in rows:
            key = (row[0], row[1])
            writer.writerow(cells(key, runs[key], "-") if key in runs else row)
    # merge.py counts a conclusion only with its result, so the evidence moves with the rows.
    merge = runpy.run_path(str(check.HERE.parent / "ledger/merge.py"))
    claims = merge["read_claims"]()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    listed = merge["hinted"](commit)
    for key, run in runs.items():
        claims.pop(key, None)
        if run["result"]["status"] != "unverified":
            claims[key] = merge["claim"](key, run, commit, listed)
    merge["write_claims"](claims, list(ALL))
    print("replaced", len(runs), "of", len(rows), "rows")


def pinned() -> None:
    """Check the profile read-only. The CLI itself has no ledger dependency."""
    pins = json.loads((check.HERE.parent / "review/pins.json").read_text())
    for name, digest in pins["inputs"].items():
        assert check.digest(ROOT / name) == digest, name
    for name, digest in pins["frozen"].items():
        assert check.digest(ROOT / "formal/experimental/b0dep/b0-v1-source" / name) == digest, name
    print(len(pins["inputs"]), "pinned inputs unchanged")


def report() -> None:
    pinned()
    cold_runs = read_run("cold", set(EXPECTED))
    warm = read_run("warm", set(EXPECTED))
    skipped = not_run()
    runs = warm | read_run("other", ALL.keys() - EXPECTED.keys() - skipped)
    for key in EXPECTED:
        assert runs[key]["result"] == cold_runs[key]["result"], key
    for key, row in runs.items():
        parity(key, row["result"])
    # Everything v1.0.1 concluded still holds, unless `spock check` rejects the source.
    old = {key: row["distinct_canonical_outcome"] for key, row in COVERAGE.items()
           if row["distinct_canonical_outcome"] != "-"}
    lost = []
    for key, outcome in old.items():
        if key in skipped:
            lost.append("::".join(key) + " (not run)")
            continue
        result = runs[key]["result"]
        if refused(result):
            lost.append("::".join(key))
        else:
            # Those outcomes are about states. A step, a refinement or a property that fails says nothing against a
            # safe one.
            broken = result["status"] == "refuted" and not (
                step_failure(result) or map_failure(result) or property_failure(result))
            assert broken == (outcome == "violation"), (key, outcome, result)
            assert result["status"] != "unverified", (key, outcome, result)
    print(f"v1.0.1 outcomes kept {len(old) - len(lost)}/{len(old)}, engine refused or not run {lost}")
    claimed = [key for key, row in runs.items() if row["result"]["status"] != "unverified"]
    with ThreadPoolExecutor(limited(6)) as pool:
        asked = claimed + [key for key, row in runs.items() if refused(row["result"])]
        print("ordinary check", Counter(pool.map(lambda key: stock(key, runs[key]["result"]), asked)))
    for key in claimed:
        if not expected(key):
            print("in no proof ledger", *key, runs[key]["result"]["status"])
    # Outcomes that the ledger has and the CLI does not. It replays none of those over the cap.
    for key in ALL:
        if key in skipped:
            print("not run", *key, (expected(key) or {}).get("status", "in no proof ledger"))
        elif expected(key) and key not in claimed:
            print("no conclusion", *key, expected(key)["status"], runs[key]["result"]["reason"])
    steps = [row["result"] for row in runs.values() if "step_properties" in row["result"]]
    print("step properties covered", len(steps), Counter(
        "a step fails" if step_failure(r) else "a state fails" if r["status"] == "refuted" else
        "hold" if r["step_properties"]["names"] else "none listed" for r in steps))
    maps = [(row["result"], e) for row in runs.values() for e in row["result"].get("refinements", [])]
    print("requests of refines", len(maps), Counter(
        "pending, " + (e["standing"] if isinstance(e["standing"], str) else "unsupported") if e["open"] else
        "fails" if map_failure(r) else "holds" for r, e in maps))
    asked = [(row["result"], e) for row in runs.values()
             for e in (about_properties(row["result"]) if {"behavior", "branching", "chances", "confined", "past", "temporal"} & row["result"].keys() else {}).get(
                 "properties", [])]
    print("properties", len(asked), Counter(
        "open" if e["open"] else "fails" if property_failure(r) else "holds" for r, e in asked))
    counts, reasons = Counter(), Counter()
    with (OUT / "corpus.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for key in ALL:
            if key in skipped:
                counts["not-run"] += 1
                writer.writerow([*key, "not-run", *["-"] * 11])
                continue
            row = runs[key]
            result = row["result"]
            counts[result["status"]] += 1
            if result.get("reason"):
                reasons[result["reason"].partition(":")[0]] += 1
            writer.writerow(cells(key, row, cold_runs.get(key, {}).get("ms", "-")))
    print(len(claimed), "conclusions", counts, reasons)


def main(mode: str, names: list[str]) -> None:
    assert len(ALL) == 294 and len(EXPECTED) == 47 and EXPECTED.keys() <= ALL.keys() == COVERAGE.keys() == CURRENT.keys()
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    os.environ.pop("SPOCK_SOURCE_TIMEOUT_MS", None)
    OUT.mkdir(parents=True, exist_ok=True)
    if mode == "cold":
        # Spread related models across batches instead of running a whole
        # family of memory-intensive replays at the same time.
        keys = list(EXPECTED)
        order = [key for i in range(WORKERS) for key in keys[i::WORKERS]]
        batch("cold", order, cold, WORKERS)
    elif mode in ("warm", "other", "some", "compare"):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp)
            os.environ["HOME"] = tmp
            check.library(check.compiler())
            if mode == "warm":
                batch(mode, EXPECTED, lambda key: invoke(key, home, mode), 1)
            elif mode in ("some", "compare"):
                batch("some", chosen(names), lambda key: invoke(key, home, mode), WORKERS)
            else:
                # What the v1.1 ledger could not decide takes longest, so it goes last.
                other = sorted((key for key in ALL if key not in EXPECTED),
                               key=lambda key: CURRENT[key]["outcome"] == "loaded")
                batch(mode, other, lambda key: invoke(key, home, mode), WORKERS)
            assert not list(home.rglob("verified.json"))
        if mode in ("some", "compare"):
            runs = compared(chosen(names))
            if mode == "some":
                update(runs)
    elif mode == "report":
        report()
    else:
        raise ValueError(mode)


if __name__ == "__main__":
    main(sys.argv[4], sys.argv[5:])

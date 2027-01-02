"""Check the predicate pattern pair and the action guard boundary outside the matrix."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from controls import ROOT
from inventory import require
from probe_attempts import check_attempts

GATE = ROOT / "spock/target/gate"
SPOCK = GATE / "spock"
DUMP = GATE / "examples/surface_ast_dump"
PROFILE = ["experimental-ghost-carriers", "experimental-generic-functions",
           "experimental-struct-lets", "experimental-predicate-patterns"]
PATTERN = "ci/language_pairs/first/pattern.spock"
GUARD = "ci/language_pairs/first/guard_match.spock"
REFUSAL = "unsupported action match guards"
STATEMENT = "TemporalStatementV11.Claim"


def exact(actual, expected, label: str) -> None:
    # In particular, false and 0.0 cannot identify property zero.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"{label}: {actual!r}")


def lowering(entry: str, models: tuple[str, str]) -> None:
    graph = json.loads(subprocess.check_output([DUMP, "--inventory", entry], cwd=ROOT))
    require(graph["entry"] == entry and [f["path"] for f in graph["files"]] == [entry], entry)
    require(sorted(graph["models"]) == sorted(models), graph["models"])
    exact(graph["lowered"], dict.fromkeys(models, REFUSAL if entry == GUARD else None), "lowering")
    expected = [] if entry == GUARD else [
        dict(model=m, temporal=["State::safe"], invariant=[], step_property=[], refinement=[], fairness=0)
        for m in sorted(models)]
    exact(sorted(graph["inventory"], key=lambda row: row["model"]), expected, "requested properties")


def collect(home: Path, entry: str, model: str) -> dict:
    command = [SPOCK, "check", entry, "--model", model]
    stock = subprocess.run(command + ["--json", "--no-cache"], cwd=ROOT, capture_output=True, timeout=90)
    log = home / f"{model}.jsonl"
    log.touch(exist_ok=False)
    env = dict(os.environ, HOME=str(home), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
               SPOCK_SOURCE_COSTS=str(log))
    answer = subprocess.run(command + ["--experimental-source-certificate"], cwd=ROOT, env=env,
                            capture_output=True, timeout=3600)
    require(not answer.stderr and (entry == GUARD or not stock.stderr), (stock.stderr, answer.stderr))
    case = dict(stock=json.loads(stock.stdout), answer=json.loads(answer.stdout),
                exits=[stock.returncode, answer.returncode],
                attempts=[json.loads(line) for line in log.read_text().splitlines()])
    print(model, case["exits"], case["stock"]["outcome"], case["stock"]["trace"],
          case["answer"], case["attempts"], flush=True)
    return case


def check(case: dict, entry: str, model: str, previous: str | None = None) -> str | None:
    stock, record, attempts = case["stock"], case["answer"], case["attempts"]
    require(stock["spec"] == entry and stock["model"] == model, "wrong ordinary request")
    require(stock["unchecked"] == [] and stock.get("back_to") is None, "incomplete ordinary check")
    result = record["result"]
    exact(record, dict(model=model, experimental=True, unsigned=True, profile=PROFILE, result=result),
          "certificate envelope")
    if entry == GUARD:
        exact(case["exits"], [150, 15], "refusal exits")
        require(stock["outcome"]["kind"] == "error" and stock["outcome"]["message"] == REFUSAL,
                "wrong guard refusal")
        exact(result, dict(status="unverified", reason="engine refused: " + REFUSAL, scope=None),
              "guard certificate")
        require(not attempts, "unexpected guard attempt")
        return None

    bad = model == "pattern_bad"
    exact(case["exits"], [int(bad), int(bad)], "pattern exits")
    outcome = dict(kind="invariant", name="State::safe") if bad else dict(kind="ok")
    exact(stock["outcome"], outcome, "ordinary outcome")
    trace = [dict(action=None, args=[], state=dict(n=0)), dict(action="State::jump", args=[], state=dict(n=2))]
    exact(stock["trace"], trace if bad else [], "ordinary trace")
    require(type(stock["distinct"]) is int and stock["distinct"] > 0, "no ordinary states")

    check_attempts(attempts, model, result)
    request = result["receipt"]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64, "invalid request")
    require(request != previous, "reused request")
    final = attempts[-1]
    require(final["route"] == ("lasso" if bad else "whole") and final["reason"] == "-", "wrong final route")
    at = dict(position=2, index=0)
    temporal = dict(request=request, properties=[dict(**at, standing="selected", open=False)])
    expected = dict(status="refuted" if bad else "verified-full", engine="finite", semantics="v1.1",
                    receipt=dict(request=request, statement=STATEMENT), temporal=temporal)
    if bad:
        # After the bad prefix the behavior can stutter at 2 or jump back to 0.
        back = result["temporal"]["lasso"]["back"]
        temporal["lasso"] = dict(states=[step["state"] for step in trace], back=None if back is None else 0)
        expected.update(states=2, failure=dict(propertyFalse=at), scope=dict(constraints=[], omitted=[], pending=[]))
    exact(result, expected, "temporal claim")
    return request


def mutations(case: dict, other: str) -> None:
    def reject(label: str, reason: str, changed: dict) -> None:
        try:
            check(changed, PATTERN, "pattern_bad", other)
        except ValueError as error:
            if str(error).split(":", 1)[0] != reason:
                raise
            print("rejected", label, reason, flush=True)
            return
        raise ValueError(f"accepted {label}")

    for label, reason, path, value in [
        ("wrong property", "ordinary outcome", ("stock", "outcome", "name"), "State::other"),
        ("wrong state", "ordinary trace", ("stock", "trace", 1, "state", "n"), 1),
        ("shifted failure", "temporal claim", ("answer", "result", "failure", "propertyFalse", "position"), 3),
        ("boolean index", "temporal claim", ("answer", "result", "failure", "propertyFalse", "index"), False),
        ("shifted slot", "temporal claim", ("answer", "result", "temporal", "properties", 0, "index"), 1),
        ("open property", "temporal claim", ("answer", "result", "temporal", "properties", 0, "open"), True),
        ("stale property", "temporal claim", ("answer", "result", "temporal", "request"), other),
        ("pending check", "temporal claim", ("answer", "result", "scope", "pending"), [["properties", 2]]),
        ("wrong profile", "certificate envelope", ("answer", "profile"), PROFILE[:-1]),
        ("swapped model", "attempt for another request", ("attempts", -1, "model"), "pattern_ok"),
        ("swapped audit", "attempt for another request", ("attempts", -1, "request"), other),
        ("wrong route", "wrong final route", ("attempts", -1, "route"), "whole"),
        ("wrong statement", "audit mismatch", ("attempts", -1, "statement"), "SourceStatementV11.Claim"),
        ("zero audit", "invalid audit process count", ("attempts", -1, "audit", "processes"), 0),
        ("zero replay", "invalid replay process count", ("attempts", -1, "replay", "processes"), 0),
    ]:
        changed = deepcopy(case)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        reject(label, reason, changed)

    attempts = case["attempts"]
    timeout = dict(attempts[-1], status="unverified", reason="resource timeout")
    reject("trailing timeout", "audit mismatch", dict(case, attempts=[*attempts, timeout]))
    changed = deepcopy(case)
    result = changed["answer"]["result"]
    result["temporal"]["request"] = result["receipt"]["request"] = other
    for attempt in changed["attempts"]:
        attempt["request"] = other
    reject("reused matching request", "reused request", changed)


def main() -> None:
    for path in (SPOCK, DUMP, ROOT / PATTERN, ROOT / GUARD):
        print(path.relative_to(ROOT), hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        lowering(PATTERN, ("pattern_ok", "pattern_bad"))
        good = check(collect(home, PATTERN, "pattern_ok"), PATTERN, "pattern_ok")
        require(good is not None, "missing positive request")
        bad = collect(home, PATTERN, "pattern_bad")
        check(bad, PATTERN, "pattern_bad", good)
        mutations(bad, good)
        guards = ("guard_match_ok", "guard_match_bad")
        lowering(GUARD, guards)
        for model in guards:
            check(collect(home, GUARD, model), GUARD, model)


if __name__ == "__main__":
    main()

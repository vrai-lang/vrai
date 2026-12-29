"""Check the guarded action pair outside the language matrix."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from inventory import require
from probe_attempts import check_attempts

ENTRY = "ci/language_pairs/first/guard_match.spock"
SOURCE = "ca5cd981e8fcebbb0388e7d7e5872c009dc22fa47e124a89004725312108d78c"
OK, BAD = "guard_match_ok", "guard_match_bad"
REFUSAL = "unsupported action match guards"
TARGET = Path("spock/target/action_guards")
GATE = TARGET / "guarded/gate"
SPOCK = GATE / "spock"
# The trace names the inner action called by jump, including its cap.
JUMP = [dict(action=None, args=[], state=dict(n=0)),
        dict(action="State::advance", args=[2], state=dict(n=1)),
        dict(action="State::advance", args=[2], state=dict(n=2))]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(actual, expected, label: str) -> None:
    # In particular, false and 0.0 are not slot zero.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"{label}: {actual!r}")


def lowering(directory: Path, refusal: str | None) -> None:
    dump = directory / "examples/surface_ast_dump"
    print(dump, digest(dump), flush=True)
    graph = json.loads(subprocess.check_output([dump, "--inventory", ENTRY]))
    require("error" not in graph, f"{dump}: {graph.get('error')}")
    require(graph["entry"] == ENTRY and [f["path"] for f in graph["files"]] == [ENTRY],
            "wrong source graph")
    models = sorted((OK, BAD))
    exact(sorted(graph["models"]), models, "wrong models")
    print(dump, graph["lowered"], graph["inventory"], flush=True)
    exact(graph["lowered"], dict.fromkeys(models, refusal), "lowering")
    expected = [] if refusal else [
        dict(model=m, invariant=["State::safe"], temporal=[], step_property=[], refinement=[], fairness=0)
        for m in models]
    exact(sorted(graph["inventory"], key=lambda row: row["model"]), expected, "requested invariants")


def collect(home: Path, model: str) -> dict:
    command = [SPOCK, "check", ENTRY, "--model", model]
    source = digest(Path(ENTRY))
    require(source == SOURCE, "changed guard fixture")
    ordinary = subprocess.run(command + ["--json", "--no-cache"], capture_output=True, timeout=90)
    stock = json.loads(ordinary.stdout)
    print(model, "ordinary", ordinary.returncode, stock["outcome"], stock["trace"], flush=True)
    require(not ordinary.stderr, ordinary.stderr)
    require(stock["spec"] == ENTRY and stock["model"] == model, "wrong ordinary request")
    require(stock["unchecked"] == [] and stock.get("back_to") is None, "incomplete ordinary check")
    if model == OK:
        # The positive answer has no witness trace to establish non-emptiness.
        require(type(stock["distinct"]) is int and stock["distinct"] > 0, "no ordinary states")
    log = home / f"{model}.jsonl"
    log.touch(exist_ok=False)
    env = dict(os.environ, HOME=str(home), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
               SPOCK_SOURCE_COSTS=str(log))
    answer = subprocess.run(command + ["--experimental-source-certificate"], env=env,
                            capture_output=True, timeout=3600)
    record = json.loads(answer.stdout)
    attempts = [json.loads(line) for line in log.read_text().splitlines()]
    print(model, "certificate", answer.returncode, record, attempts, flush=True)
    require(not answer.stderr, answer.stderr)
    require(digest(Path(ENTRY)) == source, "source changed during check")
    return dict(source=source, stock=stock, answer=record, attempts=attempts,
                exits=[ordinary.returncode, answer.returncode])


def check(case: dict, model: str, previous: str | None = None) -> str:
    bad = model == BAD
    stock, record = case["stock"], case["answer"]
    require(case["source"] == SOURCE, "stale source")
    outcome = dict(kind="invariant", name="State::safe") if bad else dict(kind="ok")
    exact(stock["outcome"], outcome, "ordinary verdict")
    exact(stock["trace"], JUMP if bad else [], "ordinary trace")

    result = record["result"]
    # The CLI profile lists CLI features only. The dumper tests the spock_types guard feature.
    exact(record, dict(model=model, experimental=True, unsigned=True,
                       profile=["experimental-ghost-carriers"], result=result), "certificate envelope")
    require(result["status"] != "unverified", f"{model} unverified: {result.get('reason')}")
    exact(case["exits"], [int(bad), int(bad)], "wrong exits")
    attempts = case["attempts"]
    check_attempts(attempts, model, result)
    request = result["receipt"]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64, "invalid request")
    require(request != previous, "reused request")
    receipt = dict(request=request, statement="SourceStatementV11.Claim")
    expected = dict(status="refuted" if bad else "verified-full", engine="finite",
                    semantics="v1.1", receipt=receipt)
    routes = {"whole", "slots"}
    if bad:
        routes = {"spans"}
        expected.update(states=len(JUMP), failure=dict(predicateFalse=dict(slot=0)),
                        scope=dict(constraints=[], omitted=[], pending=[]))
    elif result["engine"] == "induction":
        expected["engine"] = "induction"
        origin = result["receipt"].get("invariants")
        if origin is not None:
            require(origin in ("declared", "proposed"), "wrong invariant source")
            receipt["invariants"] = origin
        routes = {"proposed" if origin == "proposed" else "symbolic"}
    exact(result, expected, "guard claim")
    require(attempts[-1]["route"] in routes and attempts[-1]["reason"] == "-", "wrong final route")
    return request


def mutations(case: dict, previous: str) -> None:
    def reject(changed: dict, label: str, reason: str) -> None:
        try:
            check(changed, BAD, previous)
        except ValueError as error:
            if str(error).split(":", 1)[0] != reason:
                raise
            print("rejected", label, reason, flush=True)
            return
        raise ValueError(f"accepted {label}")

    for label, reason, path, value in [
        ("swapped model", "certificate envelope", ("answer", "model"), OK),
        ("swapped audit model", "attempt for another request", ("attempts", -1, "model"), OK),
        ("stale log", "attempt for another request", ("attempts", -1, "request"), previous),
        ("stale source", "stale source", ("source",), "0" * 64),
        ("wrong step", "ordinary trace", ("stock", "trace", 1, "state", "n"), 2),
        ("toggle cap", "ordinary trace", ("stock", "trace", 1, "args"), [1]),
        ("boolean slot", "guard claim", ("answer", "result", "failure", "predicateFalse", "slot"), False),
        ("zero replay", "invalid replay process count", ("attempts", -1, "replay", "processes"), 0),
    ]:
        changed = deepcopy(case)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        reject(changed, label, reason)

    changed = deepcopy(case)
    del changed["attempts"][-1]["audit"]
    reject(changed, "missing audit", "invalid audit process count")
    attempts = case["attempts"]
    reject(dict(case, attempts=[]), "empty log", "missing attempts")
    reject(dict(case, attempts=[*attempts, attempts[-1]]), "duplicate verdict", "multiple verdicts")
    timeout = dict(attempts[-1], status="unverified", reason="resource timeout")
    reject(dict(case, attempts=[*attempts, timeout]), "trailing timeout", "audit mismatch")
    changed = deepcopy(case)
    changed["answer"]["result"]["receipt"]["request"] = previous
    for attempt in changed["attempts"]:
        attempt["request"] = previous
    reject(changed, "matching stale receipt and log", "reused request")


def main() -> None:
    print(ENTRY, digest(Path(ENTRY)), SPOCK, digest(SPOCK), flush=True)
    for profile in ("release", "gate"):
        lowering(TARGET / "stock" / profile, REFUSAL)
    lowering(GATE, None)
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        good = check(collect(home, OK), OK)
        bad = collect(home, BAD)
        check(bad, BAD, good)
        mutations(bad, good)


if __name__ == "__main__":
    main()

"""Compare two temporal duties with and without model fairness, outside the matrix."""
from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from cases import BIN, FLAGS
from inventory import require
from probe_attempts import check_attempts

FIRST = Path("ci/language_pairs/first")
DUMP = Path(BIN).parent / "examples/surface_ast_dump"
PROFILE = ["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"]


@dataclass(frozen=True)
class Pair:
    stem: str
    actions: tuple[str, str]
    target: str
    refusal: str

    def model(self, bad: bool) -> str:
        return self.stem + ("_bad" if bad else "_ok")


DEADLINE = Pair("deadline", ("direct", "detour"), "State::quick",
                "the engine doesn't check branching properties with model fairness on ordinary path operators "
                "(use possibly_fair for fair reachability)")
HISTORY = Pair("history", ("normal", "skip"), "State::ordered",
               "cannot check pure-past safety: the check does not restrict prefixes to those with fair extensions")


def exact(actual, expected, label: str) -> None:
    # In particular, reject booleans and floats at integer positions.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), label)


def unique(fields: list) -> dict:
    require(len(fields) == len(dict(fields)), "duplicate JSON field")
    return dict(fields)


def without_fairness(pair: Pair, source: bytes) -> bytes:
    lines = source.splitlines(keepends=True)
    for action in pair.actions:
        clause = f"    fairness = [weakly_fair(State::{action})];\n".encode()
        require(lines.count(clause) == 1, f"missing or repeated fairness for {action}")
        at = lines.index(clause)
        require(at > 0 and lines[at - 1] == f"    next = State::{action};\n".encode(), "wrong fair action")
        del lines[at]
    return b"".join(lines)


def inventory(pair: Pair, entry: Path, fair: bool) -> None:
    graph = json.loads(subprocess.check_output([DUMP, "--inventory", entry]), object_pairs_hook=unique)
    models = sorted([pair.model(False), pair.model(True)])
    require(graph["entry"] == str(entry) and [f["path"] for f in graph["files"]] == [str(entry)],
            "wrong source graph")
    exact(graph["lowered"], dict.fromkeys(models), "wrong lowered models")
    expected = [dict(model=m, temporal=[pair.target], fairness=int(fair),
                     invariant=[], step_property=[], refinement=[]) for m in models]
    exact(sorted(graph["inventory"], key=lambda row: row["model"]), expected, "wrong temporal inventory")


def collect(home: Path, entry: Path, model: str, fair: bool) -> dict:
    command = [BIN, "check", entry, "--model", model]
    log = home / f"{model}-{fair}.jsonl"
    log.touch(exist_ok=False)
    env = dict(os.environ, HOME=str(home), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
               SPOCK_SOURCE_COSTS=str(log))
    stock = subprocess.run(command + ["--json", "--no-cache"], capture_output=True, timeout=90)
    answer = subprocess.run(command + FLAGS, env=env, capture_output=True, timeout=1800)
    require(not answer.stderr and (fair or not stock.stderr), (stock.stderr, answer.stderr))
    case = dict(exits=[stock.returncode, answer.returncode],
                stock=json.loads(stock.stdout, object_pairs_hook=unique),
                answer=json.loads(answer.stdout, object_pairs_hook=unique),
                attempts=[json.loads(line, object_pairs_hook=unique) for line in log.read_bytes().splitlines()])
    print(model, "fairness", int(fair), case["exits"], case["stock"]["outcome"], case["stock"]["trace"],
          case["answer"], case["attempts"], flush=True)
    return case


def check(pair: Pair, entry: Path, fair: bool, bad: bool, case: dict, seen: set[str]) -> None:
    model = pair.model(bad)
    stock, record, attempts = case["stock"], case["answer"], case["attempts"]
    require(stock["spec"] == str(entry) and stock["model"] == model, "wrong ordinary request")
    require(not {"back_to", "back_step", "witnesses"} & stock.keys(), "unexpected ordinary witness")
    result = record["result"]
    exact(record, dict(model=model, experimental=True, unsigned=True, profile=PROFILE, result=result),
          "wrong certificate envelope")
    if fair:
        exact(case["exits"], [150, 15], "wrong refusal exits")
        require(stock["outcome"]["kind"] == "error" and stock["outcome"]["message"] == pair.refusal,
                "wrong fairness restriction")
        exact(stock["trace"], [], "trace on refusal")
        exact(result, dict(status="unverified", reason="engine refused: " + pair.refusal, scope=None),
              "wrong experimental refusal")
        exact(attempts, [], "proof attempt on refusal")
        return

    exact(case["exits"], [int(bad), int(bad)], "wrong control exits")
    exact(stock["unchecked"], [], "unchecked property")
    exact(stock["outcome"], dict(kind="property", name=pair.target) if bad else dict(kind="ok"),
          "wrong ordinary target")
    deadline = pair == DEADLINE
    trace = [dict(action=None, args=[], state=dict(n=0))] if bad else []
    if bad and not deadline:
        trace.append(dict(action="State::skip", args=[], state=dict(n=2)))
    exact(stock["trace"], trace, "wrong ordinary trace")
    exact(stock.get("trace_kind"), "branching_prefix" if bad and deadline else None, "wrong trace kind")

    check_attempts(attempts, model, result)
    final = attempts[-1]
    require(final["route"] == ("miss" if bad else "whole") and final["reason"] == "-", "wrong audit route")
    request = result["receipt"]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64, "invalid request")
    require(request not in seen, "reused request")
    at = dict(position=2, index=0)
    # The older temporal reader reports a gap here. The past reader must close that same occurrence.
    gap, token = ("temporal formula", b"within(1)") if deadline else ("temporal operator", b"once(")
    standing = dict(unsupported=f"{gap} at {entry.read_bytes().index(token)}")
    prop = dict(**at, standing=standing, asks=dict(within=1) if deadline else "past", open=False)
    past = dict(request=request, properties=[prop])
    expected = dict(status="refuted" if bad else "verified-full", engine="finite", semantics="v1.1",
                    receipt=dict(request=request, statement="PastStatementV11.Claim"), past=past)
    if bad:
        # Ordinary branching stops at the trigger. The certificate continues beyond the deadline.
        states = [dict(n=n) for n in ((0, 1, 2) if deadline else (0, 2))]
        past["lasso"] = dict(back=None, states=states)
        expected.update(states=len(states), failure=dict(propertyFalse=at),
                        scope=dict(omitted=[], constraints=[], pending=[]))
    exact(result, expected, "wrong temporal claim")
    seen.add(request)


def mutations(pair: Pair, original: Path, control: Path, cases: dict) -> None:
    good, bad = cases[False, False], cases[False, True]
    refused = cases[True, True]

    def reject(label: str, reason: str, case: dict, fair: bool = False, broken: bool = True) -> None:
        try:
            check(pair, original if fair else control, fair, broken, case, set())
        except ValueError as error:
            if str(error) != reason:
                raise
            print(pair.stem, "rejected", label, flush=True)
            return
        raise ValueError(f"accepted {label}")

    reject("swapped ordinary", "wrong ordinary request", dict(bad, stock=good["stock"]))
    reject("swapped certificate", "wrong certificate envelope", dict(bad, answer=good["answer"]))
    reject("swapped log", "attempt for another request", dict(bad, attempts=good["attempts"]))
    dropped = dict(bad, stock=dict(bad["stock"], spec=str(original)))
    reject("dropped fairness", "wrong refusal exits", dropped, fair=True)
    reject("control under refusal exits", "wrong experimental refusal", dict(refused, answer=bad["answer"]), True)
    projected = deepcopy(good)
    result = projected["answer"]["result"]
    del result["past"]
    result.update(status="verified-projected", scope=dict(omitted=[["properties", 2]], constraints=[], pending=[]))
    result["receipt"]["statement"] = "SourceStatementV11.Claim"
    projected["attempts"][-1].update(status=result["status"], statement=result["receipt"]["statement"])
    reject("safety projection", "projection does not match scope", projected, broken=False)
    projected["attempts"][-1]["reason"] = "projected: properties@2"
    reject("coherent projection", "wrong audit route", projected, broken=False)

    full = deepcopy(good)
    full["answer"]["result"]["receipt"]["statement"] = "SourceStatementV11.Claim"
    full["attempts"][-1]["statement"] = "SourceStatementV11.Claim"
    reject("full safety statement", "wrong temporal claim", full, broken=False)
    for label, reason, fair, path, value in [
        ("target", "wrong ordinary target", False, ("stock", "outcome", "name"), "State::other"),
        ("prefix", "wrong ordinary trace", False, ("stock", "trace", 0, "state", "n"), False),
        ("position", "wrong temporal claim", False, ("answer", "result", "failure", "propertyFalse", "position"), 3),
        ("wrong duty", "wrong temporal claim", False, ("answer", "result", "past", "properties", 0, "asks"),
         "past" if pair == DEADLINE else dict(within=1)),
        ("open duty", "wrong temporal claim", False, ("answer", "result", "past", "properties", 0, "open"), True),
        ("trace", "wrong temporal claim", False, ("answer", "result", "past", "lasso", "states", 1, "n"), 0),
        ("stale request", "wrong temporal claim", False, ("answer", "result", "past", "request"),
         good["answer"]["result"]["receipt"]["request"]),
        ("missing audit", "invalid audit process count", False, ("attempts", -1, "audit", "processes"), 0),
        ("missing replay", "invalid replay process count", False, ("attempts", -1, "replay", "processes"), False),
        ("generic refusal", "wrong fairness restriction", True, ("stock", "outcome", "message"), "unsupported"),
        ("receipt on refusal", "wrong experimental refusal", True, ("answer", "result", "receipt"),
         bad["answer"]["result"]["receipt"]),
    ]:
        changed = deepcopy(refused if fair else bad)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        reject(label, reason, changed, fair)


def main() -> None:
    for tool in (Path(BIN), DUMP):
        print(tool, sha256(tool.read_bytes()).hexdigest(), flush=True)
    with TemporaryDirectory() as tmp:
        home = Path(tmp)
        seen = set()
        for pair in (DEADLINE, HISTORY):
            original = FIRST / f"{pair.stem}.spock"
            source = original.read_bytes()
            control = home / original.name
            control.write_bytes(without_fairness(pair, source))
            cases = {}
            for fair, entry in ((False, control), (True, original)):
                print(entry, sha256(entry.read_bytes()).hexdigest(), flush=True)
                inventory(pair, entry, fair)
                for bad in (False, True):
                    case = collect(home, entry, pair.model(bad), fair)
                    check(pair, entry, fair, bad, case, seen)
                    cases[fair, bad] = case
            mutations(pair, original, control, cases)
            require(original.read_bytes() == source, "original changed")
        require(len(seen) == 4, "missing control requests")


if __name__ == "__main__":
    main()

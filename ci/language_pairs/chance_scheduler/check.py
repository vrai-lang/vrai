"""Only the scheduler quantifier changes. Waiting forever avoids the draw."""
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
from smoke import PROFILE

MODEL = "scheduler"
ALL = "positively_all"
EXISTS = "positively_exists"
SOURCE = b"""struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action optional(self) -> State { any { self, random k in {0, 1} { State { n: k } } } }
    fn goal(self) -> Bool { self.n == 1 }
    fn reach() -> Temporal { positively_all(eventually(State::goal)) }
}
model scheduler {
    init = State::init;
    next = State::optional;
    deadlock = false;
    properties = [State::reach];
}
"""


def unique(fields: list) -> dict:
    require(len(fields) == len(dict(fields)), "duplicate JSON field")
    return dict(fields)


def exact(actual: object, expected: object, message: str) -> None:
    # JSON distinguishes false, 0 and 0.0 even inside a property or state.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def invoke(source: Path, *flags: str, log: Path | None = None) -> tuple[int, dict]:
    env = os.environ.copy()
    env.pop("SPOCK_SOURCE_COSTS", None)
    if log is not None:
        log.touch(exist_ok=False)
        env["SPOCK_SOURCE_COSTS"] = str(log)
    run = subprocess.run([BIN, "check", source, "--model", MODEL, *flags],
                         capture_output=True, text=True, env=env)
    print(*flags, "exit", run.returncode, flush=True)
    print(run.stdout, end="", flush=True)
    if log is not None:
        print(log.name, flush=True)
        print(log.read_text(), end="", flush=True)
    require(not run.stderr, run.stderr)
    return run.returncode, json.loads(run.stdout, object_pairs_hook=unique)


def ordinary(source: Path, fails: bool) -> None:
    code, stock = invoke(source, "--json", "--no-cache")
    exact(code, int(fails), "wrong ordinary exit")
    require(stock["spec"] == str(source) and stock["model"] == MODEL, "wrong ordinary request")
    require(stock["expected"] == "ok" and stock["passed"] is (not fails)
            and stock["expectation_matched"] is (not fails), "wrong ordinary assessment")
    exact(stock["unchecked"], [], "unchecked duty")
    exact(stock["outcome"], dict(kind="property", name="State::reach") if fails else dict(kind="ok"),
          "wrong ordinary outcome")
    exact(stock["trace"], [dict(action=None, args=[], state=dict(n=0))] if fails else [], "wrong initial state")
    exact(stock.get("trace_kind"), "probability_initial" if fails else None, "wrong trace kind")
    require(not {"back_to", "back_step", "witnesses"} & stock.keys(), "unexpected ordinary witness")


@dataclass
class Capture:
    code: int
    record: dict
    attempts: list[dict]

    @property
    def request(self) -> str:
        return self.record["result"]["receipt"]["request"]


def validate(capture: Capture, operator: str) -> None:
    fails = operator == ALL
    exact(capture.code, int(fails), "wrong certificate exit")
    request = capture.request
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request)
            and request != "0" * 64, "invalid request")
    at = dict(position=3, index=0)
    offset = SOURCE.index(ALL.encode())
    prop = dict(**at, asks=operator.replace("_", "-"), open=False,
                standing=dict(unsupported=f"temporal operator at {offset}"))
    chances = dict(request=request, properties=[prop])
    expected = dict(status="refuted" if fails else "verified-full", semantics="v1.1", engine="finite",
                    receipt=dict(statement="ProbStatementV11.Claim", request=request), chances=chances)
    if fails:
        chances["failing"] = dict(start=dict(n=0))
        expected.update(failure=dict(propertyFalse=at), scope=dict(omitted=[], pending=[], constraints=[]),
                        states=2)
    exact(capture.record, dict(model=MODEL, experimental=True, unsigned=True, profile=PROFILE,
                               result=expected), "wrong probability claim")

    # A projected safety proposal may leave the property for the finite attempt.
    attempts = capture.attempts
    if len(attempts) >= 2 and attempts[-2]["status"] == "verified-projected":
        proposal = attempts[-2]
        require(proposal["request"] == request and proposal["model"] == MODEL, "attempt for another request")
        require(proposal["route"] == "proposed" and proposal["statement"] == "SourceStatementV11.Claim",
                "wrong safety proposal")
        exact(proposal["omitted"], [["properties", 3]], "wrong proposal omission")
        for stage in ("audit", "replay"):
            count = proposal[stage]["processes"]
            require(type(count) is int and count > 0, "unaudited proposal")
        attempts = [*attempts[:-2], attempts[-1]]
    check_attempts(attempts, MODEL, capture.record["result"])
    final = attempts[-1]
    require(final["route"] == "whole" and final["reason"] == "-" and "omitted" not in final,
            "wrong final attempt")


def capture(source: Path, operator: str) -> Capture:
    contents = SOURCE.replace(ALL.encode(), operator.encode())
    source.write_bytes(contents)
    print(operator, source, sha256(contents).hexdigest(), flush=True)
    ordinary(source, operator == ALL)
    log = source.with_name(operator + ".jsonl")
    code, record = invoke(source, *FLAGS, log=log)
    attempts = [json.loads(line, object_pairs_hook=unique) for line in log.read_text().splitlines()]
    result = Capture(code, record, attempts)
    validate(result, operator)
    return result


def reject(label: str, forged: Capture, reason: str = "wrong probability claim") -> None:
    try:
        validate(forged, ALL)
    except ValueError as error:
        if str(error) != reason:
            raise
        print("rejected", label, reason)
        return
    raise ValueError(f"accepted {label}")


def mutations(universal: Capture, existential: Capture) -> None:
    forged = deepcopy(universal)
    forged.record["result"]["chances"]["request"] = existential.request
    reject("swapped chances", forged)
    forged.record["result"]["receipt"]["request"] = existential.request
    reject("swapped chances and receipt", forged, "attempt for another request")
    for field, value in (("asks", "positively-exists"), ("index", False), ("open", True)):
        forged = deepcopy(universal)
        forged.record["result"]["chances"]["properties"][0][field] = value
        reject(f"changed {field}", forged)
    forged = deepcopy(universal)
    forged.record["result"]["chances"]["properties"] = []
    reject("missing duty", forged)
    forged = deepcopy(universal)
    forged.record["result"]["failure"]["propertyFalse"]["index"] = False
    reject("boolean failure index", forged)
    forged = deepcopy(universal)
    forged.record["result"]["chances"]["failing"]["start"]["n"] = 1
    reject("changed failing start", forged)
    for stage in ("replay", "audit"):
        forged = deepcopy(universal)
        forged.attempts[-1][stage]["processes"] = 0
        reject(f"missing {stage}", forged, f"invalid {stage} process count")


if __name__ == "__main__":
    print(BIN, sha256(Path(BIN).read_bytes()).hexdigest(), flush=True)
    require(SOURCE.count(ALL.encode()) == 1, "expected one scheduler operator")
    with TemporaryDirectory() as home:
        path = Path(home) / "chances.spock"
        universal = capture(path, ALL)
        existential = capture(path, EXISTS)
        require(universal.request != existential.request, "reused request")
        mutations(universal, existential)

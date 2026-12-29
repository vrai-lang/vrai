"""Exercise both pruning predicates at the F0030 excluded-successor boundary."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from string import Template
import subprocess
import tempfile

from cases import BIN, FLAGS
from inventory import require
from probe_attempts import check_attempts
from smoke import PROFILE


SOURCE = Template("""struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: (self.n + 1) % 3 } }
    fn small(self) -> Bool { self.n < 2 }
    fn state_limit(self) -> Bool { self.n <= $state }
    fn step_limit(self, after: State) -> Bool { after.n <= $step }
}
model boundary {
    init = State::init;
    next = State::next;
    constraints = [State::state_limit];
    step_constraints = [State::step_limit];
    invariants = [State::small];
}
""")
MODEL = "boundary"
SLOTS = [["constraints", 2], ["step_constraints", 3]]
TRACE = [{"n": 0}, {"n": 1}, {"n": 2}]
STATUS = ("verified-full-constrained", "refuted-at-excluded-successor", "refuted")


def exact(actual: object, expected: object, reason: str) -> None:
    # Python equality alone would allow False or 0.0 at an integer slot.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), reason)


def ordinary(stock: dict, entry: str, bound: int) -> None:
    require(stock["spec"] == entry and stock["model"] == MODEL, "wrong ordinary request")
    outcome = dict(kind="invariant", name="State::small") if bound else dict(kind="ok")
    require(stock["outcome"] == outcome and stock["expectation_matched"] is (bound == 0)
            and stock["unchecked"] == [] and stock.get("back_to") is None, "wrong ordinary outcome")
    require(isinstance(stock["trace"], list), "missing trace array")
    exact([step["state"] for step in stock["trace"]], TRACE if bound else [], "wrong ordinary trace")


def certified(answer: dict, attempts: list[dict], bound: int) -> str:
    result = answer["result"]
    require(result["status"] == STATUS[bound], f"expected {STATUS[bound]}, got {result}")
    # A successful induction proposal can precede an equally strong finite proof.
    if not bound and len(attempts) == 2 and attempts[0]["status"] == STATUS[0]:
        require(attempts[0]["route"] == "proposed" and attempts[1]["route"] == "whole",
                "unexpected second proof")
        check_attempts(attempts[:1], MODEL, result)
        attempts = attempts[1:]
    check_attempts(attempts, MODEL, result)
    request = result["receipt"]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64, "invalid request")
    receipt = dict(request=request, statement="SourceStatementV11.Claim")
    scope = dict(constraints=SLOTS, omitted=[], pending=[])
    expected = dict(status=STATUS[bound], engine="finite", semantics="v1.1", scope=scope, receipt=receipt)
    if bound == 1:
        witness = dict(constraints=SLOTS, invariant=0, trace=TRACE)
        receipt.update(statement="ExcludedStatementV11.Claim", excluded_successor=witness)
        expected.update(states=3, failure=dict(excludedInvariant=dict(index=0)), excluded_successor=witness)
    elif bound == 2:
        expected.update(states=3, failure=dict(predicateFalse=dict(slot=0)))
    exact(answer, dict(model=MODEL, profile=PROFILE, experimental=True, unsigned=True, result=expected),
          "wrong certificate")
    return request


def invoke(entry: str, flags: list[str], bound: int, log: Path) -> dict:
    log.write_text("")
    command = [BIN, "check", entry, "--model", MODEL, *flags]
    proc = subprocess.run(command, capture_output=True, text=True, env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)))
    # Preserve even a refusal, crash or malformed response before interpreting it.
    print(json.dumps(dict(command=command, exit=proc.returncode, stdout=proc.stdout,
                          stderr=proc.stderr, attempts=log.read_text())), flush=True)
    require(proc.returncode == int(bound != 0) and not proc.stderr, "unexpected CLI exit or diagnostic")
    return json.loads(proc.stdout)


def mutations(answer: dict, attempts: list[dict], bound: int, other: dict) -> int:
    rejected = 0

    def reject(changed: dict, name: str, reason: str = "wrong certificate") -> None:
        nonlocal rejected
        try:
            certified(changed, attempts, bound)
        except ValueError as error:
            if str(error) != reason:
                raise
            rejected += 1
        else:
            raise ValueError(f"accepted {name} at bound {bound}")

    changed = deepcopy(answer)
    changed["result"]["receipt"] = other["receipt"]
    reject(changed, "swapped receipt", "attempt for another request")
    for index in (0, 1):
        changed = deepcopy(answer)
        result = changed["result"]
        result["scope"]["constraints"].pop(index)
        if bound == 1:
            for copy in (result, result["receipt"]):
                copy["excluded_successor"]["constraints"].pop(index)
        reject(changed, "dropped filter")
    if bound == 1:
        for invalid in (False, 0.0):
            changed = deepcopy(answer)
            result = changed["result"]
            result["failure"]["excludedInvariant"]["index"] = invalid
            for copy in (result, result["receipt"]):
                copy["excluded_successor"]["invariant"] = invalid
            reject(changed, "untyped invariant")
        changed = deepcopy(answer)
        result = changed["result"]
        for copy in (result, result["receipt"]):
            copy["excluded_successor"]["trace"][1]["n"] = 2
        reject(changed, "jumped trace")
        changed = deepcopy(answer)
        changed["result"]["receipt"]["excluded_successor"]["trace"][-1]["n"] = 1
        reject(changed, "wrong receipt endpoint")
    if bound == 2:
        for key in ("result", "receipt"):
            changed = deepcopy(answer)
            result = changed["result"]
            target = result if key == "result" else result["receipt"]
            target["excluded_successor"] = dict(constraints=SLOTS, invariant=0, trace=TRACE)
            reject(changed, "excluded payload on admitted failure")
    return rejected


def controls(path: Path) -> None:
    entry = str(path.relative_to(Path.cwd()))
    log = path.with_suffix(".jsonl")
    cases = {}
    requests = set()
    # Three is permissive for the whole cycle and keeps the two bound-2 sources distinct.
    for state_limits in (True, False):
        for bound in range(3):
            limits = (bound, 3) if state_limits else (3, bound)
            path.write_text(SOURCE.substitute(state=limits[0], step=limits[1]))
            print("state, step", limits, "sha256", sha256(path.read_bytes()).hexdigest(), flush=True)
            stock = invoke(entry, ["--json", "--no-cache"], bound, log)
            ordinary(stock, entry, bound)
            answer = invoke(entry, FLAGS, bound, log)
            attempts = [json.loads(line) for line in log.read_text().splitlines()]
            request = certified(answer, attempts, bound)
            require(request not in requests, "reused request across distinct sources")
            requests.add(request)
            cases[state_limits, bound] = answer, attempts

    rejected = 0
    for (state_limits, bound), (answer, attempts) in cases.items():
        other, _ = cases[not state_limits, bound]
        rejected += mutations(answer, attempts, bound, other["result"])
    print(f"Passed {len(cases)} ordinary and {len(cases)} experimental results, rejected {rejected} mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as directory:
        controls(Path(directory) / "boundary.spock")

"""An audited invariant match must not survive a checked predicate fault."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import grades
from cases import BIN, CLI, FLAGS
from inventory import require
from test_grades import responses

FIXTURE = CLI / "fixed_faults.spock"
MODEL = "ordered"
EXPECT = "invariant(State::breaks_at_one)"
Reply = tuple[int, dict]


def observe(source: Path, duties: str) -> tuple[Reply, Reply, Reply]:
    template = FIXTURE.read_text()
    require(template.count("    fn add(self)") == template.count("[State::add]") == 1,
            "fixed_faults fixture changed")
    toggle = template.replace("    fn add(self)", """    fn safe(self) -> Bool { self.n <= 1 }
    fn breaks_at_one(self) -> Bool { self.n == 0 }
    fn add(self)""").replace("[State::add]", f"[State::safe, {duties}]")
    source.write_text(toggle + f"\nmodel {MODEL} {{ ..add; expect = {EXPECT}; }}\n")
    print(duties, sha256(source.read_bytes()).hexdigest(), flush=True)

    def run(*flags: str) -> Reply:
        reply = grades.check(source, MODEL, *flags)
        print(*flags, reply[0], json.dumps(reply[1]), flush=True)
        return reply

    return run("--json", "--no-cache"), run(*FLAGS), run(*FLAGS, grades.GRADE)


def validate(source: Path, fault: int | None, ordinary: Reply, raw: Reply, answer: Reply) -> str:
    exit_code, report = ordinary
    # Ordinary search stops at the first failure. The checked occurrence
    # can instead be a later fault, even when the expectation matched.
    matched = fault != 1
    require(report["model"] == MODEL and report["expected"] == EXPECT and report["expectation_matched"] is matched
            and report["passed"] is matched and report["unchecked"] == []
            and exit_code == (0 if matched else 150), report)
    states = [step["state"] for step in report["trace"]]
    require(json.dumps(states) == json.dumps([{"n": 0}, {"n": 1}]), report)
    outcome = report["outcome"]
    if matched:
        require(outcome == {"kind": "invariant", "name": "State::breaks_at_one"}, outcome)
    else:
        require(outcome["kind"] == "error" and outcome["cause"] == "undefined"
                and "State::add" in outcome["message"], outcome)

    # Feed the same CLI responses to the shared checks and their mutations.
    with responses(ordinary, raw, answer):
        if fault is None:
            record = grades.graded(source, MODEL, EXPECT, EXPECT, True)
            grade = record["test_grade"]["grade"]
            require(grade["setting"] == "invariants" and grade["occurrence"] == {"position": 2, "index": 1},
                    grade)
            result = record["result"]
            failure = {"predicateFalse": {"slot": 1}}
        else:
            code, _ = grades.compared(source, MODEL)
            require(code == 1, ("wrong fault exit", code))
            result = grades.open_grade(source, MODEL, "refuted")
            failure = {"predicateFault": {"slot": fault}}
    scope = {"constraints": [], "omitted": [["expect", 3]], "pending": []}
    request = result["receipt"]["request"]
    require(raw[1]["model"] == MODEL and re.fullmatch("[0-9a-f]{64}", request)
            and result["receipt"]["statement"] == "SourceStatementV11.Claim"
            and result["engine"] == "finite" and type(result["states"]) is int and result["states"] == 2
            and json.dumps(result["scope"], sort_keys=True) == json.dumps(scope, sort_keys=True)
            and json.dumps(result["failure"]) == json.dumps(failure), result)
    return request


def check(source: Path) -> None:
    positive = observe(source, "State::breaks_at_one")
    later = observe(source, "State::breaks_at_one, State::add")
    earlier = observe(source, "State::add, State::breaks_at_one")
    requests = {validate(source, None, *positive), validate(source, 2, *later), validate(source, 1, *earlier)}
    require(len(requests) == 3, ("reused request", requests))

    def reject(label: str, fault: int | None, ordinary: Reply, raw: Reply, answer: Reply) -> None:
        try:
            validate(source, fault, ordinary, raw, answer)
        except ValueError:
            print("rejected", label)
            return
        raise ValueError(f"accepted {label}")

    proof = positive[2][1]["test_grade"]
    for slot, (ordinary, raw, (code, record)) in [(2, later), (1, earlier)]:
        reject(f"spliced grade at fault {slot}", slot, ordinary, raw, (code, dict(record, test_grade=proof)))
    ordinary, raw, (code, record) = earlier
    changed = deepcopy(record)
    changed["result"]["failure"]["predicateFault"]["slot"] = True
    reject("boolean slot", 1, ordinary, raw, (code, changed))
    reject("boolean slot in both replies", 1, ordinary, (code, changed), (code, changed))
    changed = deepcopy(record)
    changed["result"]["receipt"]["request"] = proof["request"]
    reject("changed fault request", 1, ordinary, raw, (code, changed))
    reject("changed raw exit", 1, ordinary, (0, raw[1]), (code, record))
    ordinary, raw, (code, record) = positive
    changed = deepcopy(record)
    changed["test_grade"]["request"] = later[1][1]["result"]["receipt"]["request"]
    reject("changed grade request", None, ordinary, raw, (code, changed))


if __name__ == "__main__":
    print("sha256", BIN, sha256(Path(BIN).read_bytes()).hexdigest(), flush=True)
    with TemporaryDirectory() as tmp:
        check(Path(tmp) / "ordered_faults.spock")
    print("experimental fault grade controls passed")

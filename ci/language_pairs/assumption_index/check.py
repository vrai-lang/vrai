"""Check the first non-true inherited assumption against the experimental grade."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import grades
from cases import BIN, FLAGS
from inventory import require
from test_grades import responses

FIXTURE = grades.PAIRS / "last/assumptions.spock"
EXPECT = "assumption(positive)"
Reply = tuple[int, dict]


def prepare(source: Path) -> None:
    stateless, marker, _ = FIXTURE.read_text().partition("struct State")
    require(marker and stateless.count("assumptions = [positive];") == 1, "assumptions fixture changed")
    settings = "assumptions = [yes, positive, divides]; expect = assumption(positive);"
    source.write_text(stateless.replace("assumptions = [positive];", settings) + """fn yes() -> Bool { true }
fn divides() -> Bool { 1 / N == 1 }
model swapped { ..alone_bad; assumptions = [yes, divides, positive]; }
""")
    for path in (Path(BIN), FIXTURE, source):
        print("sha256", path, sha256(path.read_bytes()).hexdigest(), flush=True)


def observe(source: Path, model: str) -> tuple[Reply, Reply, Reply]:
    def run(*flags: str) -> Reply:
        code, record = grades.check(source, model, *flags)
        print(model, *flags, "exit", code, json.dumps(record), flush=True)
        return code, record

    return run("--json", "--no-cache"), run(*FLAGS), run(*FLAGS, grades.GRADE)


def validate(source: Path, model: str, ordinary: Reply, raw: Reply, answer: Reply) -> str:
    code, report = ordinary
    matched = model == "alone_bad"
    require(report["model"] == model and report["expected"] == EXPECT and report["unchecked"] == []
            and report["expectation_matched"] is matched and report["passed"] is matched, report)
    # Replay the observed replies through the same checks used for the mutations.
    with responses(ordinary, raw, answer):
        if model == "swapped":
            outcome = report["outcome"]
            require(code == 150 and outcome["kind"] == "error" and outcome["cause"] == "undefined"
                    and "divides" in outcome["message"], report)
            raw_code, _ = grades.compared(source, model)
            require(raw_code == 1, ("undefined exit", raw_code))
            result = grades.open_grade(source, model, "assumptions-refuted")
            names = ["yes", "divides", "positive"]
            failure = {"undefined": 1}
        else:
            record = grades.graded(source, model, EXPECT, EXPECT if matched else "ok", matched)
            result = record["result"]
            names = ["yes", "positive", "divides"]
            failure = {"false": 1} if matched else None

    # Replacing N or the list keeps the inherited slots: N, assumptions, expect.
    entries = [dict(position=1, index=i, name=name) for i, name in enumerate(names)]
    receipt = result["receipt"]
    require(raw[1]["model"] == model and receipt["statement"] == "AssumeStatementV11.Claim"
            and re.fullmatch("[0-9a-f]{64}", receipt["request"]), raw)
    require(json.dumps(result["assumptions"], sort_keys=True) == json.dumps(entries, sort_keys=True)
            and json.dumps(result["omitted"]) == json.dumps([["expect", 2]])
            and json.dumps(result.get("failure")) == json.dumps(failure), result)
    return receipt["request"]


def check(source: Path) -> None:
    prepare(source)
    checked = observe(source, "alone_ok")
    failed = observe(source, "alone_bad")
    fault = observe(source, "swapped")
    checked_request = validate(source, "alone_ok", *checked)
    failed_request = validate(source, "alone_bad", *failed)
    fault_request = validate(source, "swapped", *fault)
    require(len({checked_request, failed_request, fault_request}) == 3, "reused request")

    ordinary, raw, (code, record) = failed
    proof = record["test_grade"]
    # Test the shared binding itself, independently of the fixture-specific list check.
    result = raw[1]["result"]
    require(grades.binds_failure(result, proof), (result, proof))
    for field, value in [("name", result["assumptions"][2]["name"]), ("index", True), ("position", 2)]:
        changed = deepcopy(result)
        changed["assumptions"][1][field] = value
        require(not grades.binds_failure(changed, proof), ("accepted", field, value))
        print("rejected", field, value)

    stale = deepcopy(record)
    stale["test_grade"]["request"] = checked_request
    fault_ordinary, fault_raw, (fault_code, ungraded) = fault
    leaked = dict(ungraded, test_grade=dict(proof, request=fault_request))
    for label, model, replies in [
        ("stale request", "alone_bad", (ordinary, raw, (code, stale))),
        ("grade on undefined", "swapped", (fault_ordinary, fault_raw, (fault_code, leaked))),
    ]:
        try:
            validate(source, model, *replies)
        except ValueError:
            print("rejected", label)
        else:
            raise ValueError(f"accepted {label}")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp) / "assumptions.spock")
    print("experimental assumption index controls passed")

"""Keep the retry refutation independent of the ordinary test expectation."""
from copy import deepcopy
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cases import BIN, FLAGS
from grades import GRADE
from inventory import require
from run import digest
from validate import CORPUS, check_target, final_audit, read_evidence, same_json, source_target, unique

REFERENCE = Path("spock/examples/retry_delivery.spock")
MODEL = "scheduler_can_refuse"
OUTCOME = dict(kind="property", name="State::delivery_guaranteed")
EXPECT = b"    expect = property(State::delivery_guaranteed);\n"
OK = b"    expect = ok;\n"


def invoke(source: Path, *flags: str, log: Path | None = None) -> tuple[int, dict]:
    env = os.environ.copy()
    if log is not None:
        env["SPOCK_SOURCE_COSTS"] = str(log)
    run = subprocess.run([BIN, "check", source, "--model", MODEL, *flags],
                         env=env, text=True, capture_output=True)
    require(run.stdout and not run.stderr, (flags, run.returncode, run.stderr[:500]))
    return run.returncode, json.loads(run.stdout, object_pairs_hook=unique)


@dataclass
class Capture:
    code: int
    record: dict
    attempts: list[dict]

    @property
    def request(self) -> str:
        return self.record["result"]["receipt"]["request"]


def validate(capture: Capture, explicit: bool) -> None:
    record = capture.record
    result = record["result"]
    require("test_grade" not in record, "unexpected probability grade")
    require(same_json(record, dict(model=MODEL, experimental=True, unsigned=True,
                                  profile=CORPUS["PROFILE"], result=result)), "wrong envelope")
    require(type(capture.code) is int and capture.code == 1, "wrong raw exit")
    require(result["status"] == "refuted" and result["engine"] == "finite"
            and "engine_comparison" not in result, result)
    omitted = [["expect", 4]] if explicit else []
    require(same_json(result["scope"], dict(omitted=omitted, constraints=[], pending=[])), "wrong scope")
    if explicit:
        require(same_json(result["omissions"], [dict(setting=["expect", 4], reason={"test-expectation": "ok"})]),
                "wrong expectation")
    else:
        require("omissions" not in result, "unexpected omission")

    chances = result["chances"]
    require(chances["request"] == capture.request, "wrong chances request")
    require(same_json(chances["failing"], dict(start=dict(delivered=False))), "wrong start")
    require(same_json(result["failure"], dict(propertyFalse=dict(position=3, index=0))), "wrong slot")
    prop, = chances["properties"]
    require(type(prop["position"]) is int and type(prop["index"]) is int, "invalid property slot")
    CORPUS["shaped"](result)
    check_target(result, "property", "delivery_guaranteed", 3, True)
    # A projected safety proposal can precede the final probability audit.
    for attempt in capture.attempts:
        require(attempt["model"] == MODEL and attempt["request"] == capture.request, "wrong attempt request")
        if attempt["status"] == "verified-projected":
            require(same_json(attempt["omitted"], [["properties", 3], *omitted]), "wrong proposal")
    final_audit(capture.attempts, result, {"whole"})


def certificate(source: Path, label: str, explicit: bool, *extra: str) -> Capture:
    log = source.with_name(label + ".jsonl")
    code, record = invoke(source, *FLAGS, *extra, log=log)
    attempts = []
    for line in log.read_text().splitlines():
        row = json.loads(line, object_pairs_hook=unique)
        attempts.append({k: row[k] for k in ("model", "request", "route", "statement", "status", "reason", "omitted")
                         if k in row} | {k: row[k]["processes"] for k in ("audit", "replay")})
    print(label, code, json.dumps(record), json.dumps(attempts), flush=True)
    capture = Capture(code, record, attempts)
    validate(capture, explicit)
    return capture


def reject(label: str, forged: Capture, reason: str) -> None:
    try:
        validate(forged, True)
    except ValueError as error:
        if str(error) != reason:
            raise
        print("rejected", label, reason)
        return
    raise ValueError(f"accepted {label}")


def mutations(bare: Capture, wrong: Capture, graded: Capture, matched_exit: int) -> None:
    forged = deepcopy(wrong)
    forged.record["result"]["chances"]["request"] = bare.request
    reject("swapped chances", forged, "wrong chances request")
    forged.record["result"]["receipt"]["request"] = bare.request
    reject("swapped receipt and chances", forged, "wrong attempt request")

    forged = deepcopy(wrong)
    forged.code = matched_exit
    reject("ordinary exit", forged, "wrong raw exit")
    forged = deepcopy(wrong)
    forged.record["result"]["failure"]["propertyFalse"]["index"] = 1
    reject("shifted property", forged, "wrong slot")
    forged = deepcopy(graded)
    forged.record["test_grade"] = dict(statement="GradeStatementV11.Claim", request=graded.request, slot=None,
                                     grade=dict(position=4, expected=dict(kind="ok", name=None), actual=OUTCOME,
                                                setting="properties", occurrence=dict(position=3, index=0),
                                                matched=False))
    reject("counterfeit grade", forged, "unexpected probability grade")


def variant(source: Path, original: bytes, explicit: bool) -> Capture:
    label = "ok" if explicit else "absent"
    source.write_bytes(original.replace(EXPECT, OK if explicit else b""))
    require(source_target(str(source), MODEL, "chance.retry") == ("property", "delivery_guaranteed", 3),
            "wrong source target")
    code, ordinary = invoke(source, "--json", "--no-cache")
    print(label, digest(source), "ordinary", code, ordinary["outcome"], flush=True)
    require(code == 1 and ordinary["model"] == MODEL and ordinary["outcome"] == OUTCOME
            and ordinary["unchecked"] == [] and ordinary["expected"] == "ok"
            and ordinary["expectation_matched"] is False and ordinary["passed"] is False, ordinary)
    return certificate(source, label, explicit)


def main(source: Path) -> None:
    # Both new runs expect success by default or explicitly. Only the archived
    # matching test supplies a discriminating ordinary exit. Never rerun it.
    reference = read_evidence()["cases"]["chance.retry"][1]
    matched_exit, report = reference["stock"]
    require(reference["files"] == {str(REFERENCE): digest(REFERENCE)}
            and report["outcome"] == OUTCOME and matched_exit == 0, "wrong reference")
    original = REFERENCE.read_bytes()
    require(original.count(EXPECT) == 1 and b"    const CAN_REFUSE = true;\n" in original, "fixture drift")
    print("archived ordinary", matched_exit, report["outcome"])

    # Reuse the same scratch pathname so it cannot explain distinct requests.
    bare = variant(source, original, explicit=False)
    wrong = variant(source, original, explicit=True)
    require(wrong.request != bare.request, "reused request")
    graded = certificate(source, "grade", True, GRADE)
    require(same_json(graded.record, wrong.record), "grade flag changed the raw answer")
    mutations(bare, wrong, graded, matched_exit)


if __name__ == "__main__":
    with TemporaryDirectory() as home:
        main(Path(home) / REFERENCE.name)

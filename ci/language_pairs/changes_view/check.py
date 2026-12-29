"""Change a fairness view without changing the requested path or model."""
from copy import deepcopy
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

# The shared corpus contract relies on assertions. Refuse before collection.
if not __debug__:
    raise SystemExit("changes view checks require assertions")

from candidate_checks import check_extended, ordinary
from cases import BIN, FLAGS
from expansion import SOURCES, fixture
from inventory import require
from probe_attempts import check_attempts
from validate import CORPUS


ENTRY = fixture("last/schedule")
MODEL = "changes_ok"
KEY = "fairness.changes"


def sources() -> tuple[bytes, bytes]:
    original = Path(ENTRY).read_bytes()
    require(sha256(original).hexdigest() == SOURCES[ENTRY], "changed schedule fixture")
    start = original.index(b"model changes_ok {")
    end = original.index(b"\n}", start)
    body = original[start:end]
    view = b"changes: fn(s: State) { s.n == 1 }"
    require(body.count(view) == 1, "expected one selected view")
    edited = original[:start] + body.replace(view, view.replace(b"1", b"0")) + original[end:]
    require(sum(a != b for a, b in zip(original, edited, strict=True)) == 1, "expected one byte edit")
    return original, edited


def collect(root: Path, source: bytes) -> dict:
    path = root / ENTRY
    path.parent.mkdir(parents=True)
    path.write_bytes(source)
    cmd = [Path(BIN).resolve(), "check", ENTRY, "--model", MODEL]
    case = {}
    for mode, flags in (("stock", ["--json", "--no-cache"]), ("answer", FLAGS)):
        log = root / f"{mode}.jsonl"
        log.touch(exist_ok=False)
        proc = subprocess.run(cmd + flags, cwd=root, env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)),
                              text=True, capture_output=True)
        # Preserve the raw route, omissions and diagnostics even on refusal.
        raw = log.read_text()
        print(root.name, ENTRY, MODEL, flags, "exit", proc.returncode, proc.stdout, proc.stderr,
              raw, flush=True)
        require(not proc.stderr, (mode, proc.stderr))
        case[mode] = [proc.returncode, CORPUS["decode_record"](proc.stdout)]
        attempts = [CORPUS["decode_record"](line) for line in raw.splitlines()]
        if mode == "stock":
            require(not attempts, "unexpected ordinary attempts")
        else:
            case["attempts"] = attempts
    return case


def validate(case: dict, broken: bool) -> str:
    _, stock = case["stock"]
    require(stock["spec"] == ENTRY and stock["model"] == MODEL, "wrong ordinary target")
    states = ordinary(KEY, case, broken)
    code, answer = case["answer"]
    result = answer["result"]
    require(answer["experimental"] is True and answer["unsigned"] is True
            and answer["profile"] == CORPUS["PROFILE"] and answer["model"] == MODEL,
            "wrong experimental target")
    require(type(code) is int and code == int(broken), "wrong experimental exit")
    attempts = case["attempts"]
    check_attempts(attempts, MODEL, result)
    request = CORPUS["statement"](result, "BehaviorStatementV11.Claim")
    require(isinstance(request, str) and request != "0" * 64, "empty request")
    # Compare the audited behavior with the typed ordinary states and loop.
    final = attempts[-1]
    audit = dict(final, audit=final["audit"]["processes"], replay=final["replay"]["processes"])
    check_extended(KEY, dict(attempts=[*attempts[:-1], audit]), MODEL, result, request, states, broken)
    CORPUS["shaped"](result)
    return request


def controls(case: dict, other: dict, broken: bool) -> None:
    def reject(changed: dict, label: str, reason: str) -> None:
        try:
            validate(changed, broken)
        except ValueError as error:
            require(str(error) == reason, (label, str(error)))
            print("rejected", label, reason)
        else:
            raise ValueError(f"accepted {label}")

    changed = deepcopy(case)
    changed["answer"][1]["result"]["receipt"] = other["answer"][1]["result"]["receipt"]
    reject(changed, "transplanted receipt", "attempt for another request")

    changed = deepcopy(case)
    changed["attempts"][-1]["audit"]["processes"] = 0
    reject(changed, "unaudited final attempt", "invalid audit process count")

    changed = deepcopy(case)
    changed["answer"][1]["result"]["behavior"]["views"].clear()
    reject(changed, "missing view", "wrong claim, scope or witness")

    changed = deepcopy(case)
    changed["answer"][1]["result"]["behavior"]["fairness"][1]["strong"] = False
    reject(changed, "weakened fairness", "wrong claim, scope or witness")

    if broken:
        changed = deepcopy(case)
        changed["stock"][1]["back_to"] = False
        reject(changed, "boolean ordinary loop", "wrong Rust loop")
        changed = deepcopy(case)
        changed["answer"][1]["result"]["behavior"]["lasso"]["back"] = False
        reject(changed, "boolean checked loop", "wrong claim, scope or witness")


def main() -> None:
    original, edited = sources()
    # As in last/probe.py, keep cold linker warnings out of checker stderr.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    with tempfile.TemporaryDirectory() as tmp:
        good = collect(Path(tmp) / "original", original)
        bad = collect(Path(tmp) / "edited", edited)
    require(validate(good, False) != validate(bad, True), "reused request")
    controls(good, bad, False)
    controls(bad, good, True)
    print("Two distinct behavior audits, full and refuted on 0 -> 2 -> 0. All controls passed.")


if __name__ == "__main__":
    main()

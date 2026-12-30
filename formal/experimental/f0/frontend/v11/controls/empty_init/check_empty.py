"""Live and offline controls for the optional empty-init comparison.

An early f0 refusal has no scope, receipt or position. Require a separate
initializer proof and a typed zero-generation report for a match. Only an
independently audited projected success can support a mismatch.

The local justfile runs the scripts at the repository root, as required by
the shared evidence imports. The validate recipe needs no built binaries.
"""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from dataclasses import asdict, dataclass
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
from typing import Literal
import uuid

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
ENTRY = str((HERE / "cases.spock").relative_to(ROOT))
sys.path[:0] = [str(ROOT / "ci/language_coverage"), str(ROOT / "ci/language_pairs/last")]
from cases import BIN, DUMPS, FLAGS
from decl_evidence import PROFILE
from grade_controls import attempt, tool_digests
from grade_evidence import audit_errors, check_costs, exact, invalid_number, semantics, unique
from grades import GRADE
from inventory import require
from run import digest

CLAIM = "SourceStatementV11.Claim"
CACHE_CASES = {"empty", "excluded", "admitted", "shifted_admitted"}
Outcome = Literal["empty_init", "ok", "undefined", "assumption_fault", "assumption", "invariant", "view"]


@dataclass(frozen=True)
class Case:
    model: str
    parent: str | None
    keys: tuple[str, ...]
    outcome: Outcome = "empty_init"
    generated: int = 0
    expected: str | None = "empty_init"
    position: int = 2
    unchecked: tuple[str, ...] = ()
    constraint: int | None = None

    def comparison(self) -> str | None:
        if (self.expected != "empty_init" or self.unchecked
                or {"properties", "view", "fairness"}.intersection(self.keys)):
            return None
        if self.outcome == "ok" or (self.outcome == "empty_init" and self.generated == 0):
            return self.outcome
        return None


# Test oracles only. The checker receives the source and model without hints.
CASES = (
    Case("empty", "base", ("init",)),
    Case("shifted", None, ("init", "next", "invariants", "expect"), position=3),
    Case("assumed", "empty", ("assumptions",)),
    Case("excluded", "base", ("init", "constraints"), generated=4, constraint=3),
    Case("filtered_zero", "excluded", ("init",), constraint=3),
    Case("fault", "base", ("init",), "undefined"),
    Case("disabled_then_fault", "base", ("init",), "undefined"),
    Case("late_fault", "excluded", ("init",), "undefined", generated=2, constraint=3),
    Case("earlier_violation", "late_fault", ("invariants",), "invariant", generated=2, constraint=3),
    Case("contradicted", "empty", ("assumptions",), "assumption"),
    Case("masked_fault", "fault", ("assumptions",), "assumption"),
    Case("assumption_fault", "empty", ("assumptions",), "assumption_fault"),
    Case("constraint_fault", "base", ("constraints",), "undefined", generated=1, constraint=3),
    Case("constraint_empty", "constraint_fault", ("init",), constraint=3),
    Case("with_property", "empty", ("properties",), unchecked=("State::done",)),
    Case("with_fairness", "empty", ("fairness",)),
    Case("with_view", "empty", ("view", "expect"), "view", expected=None),
    Case("want_ok", "empty", ("expect",), expected="ok"),
    Case("want_invariant", "empty", ("invariants", "expect"), expected="invariant(State::small)"),
    Case("admitted", "empty", ("init", "invariants"), "ok", generated=3),
    Case("shifted_admitted", "shifted", ("init",), "ok", generated=3, position=3),
)


@dataclass
class Call:
    code: int
    answer: dict
    attempts: list[dict]
    cached: bool = False


def invoke(case: Case, flags: list[str], cache: Path, *, exhaust: bool = False) -> Call:
    log = cache.parent / "attempts.jsonl"
    log.write_text("")
    command = [BIN, "check", ENTRY, "--model", case.model, *flags]
    env = dict(os.environ, SPOCK_CACHE_DIR=str(cache), SPOCK_SOURCE_COSTS=str(log))
    if exhaust:
        env["SPOCK_SOURCE_TIMEOUT_MS"] = "1"
    proc = subprocess.run(command, text=True, capture_output=True, env=env)
    require(proc.stdout, (command, proc.returncode, proc.stderr[:500]))
    answer = json.loads(proc.stdout, object_pairs_hook=unique, parse_constant=invalid_number)
    rows = [attempt(line) for line in log.read_text().splitlines()]
    # The CLI's cache note checks cache use only. All outcomes below are typed JSON.
    return Call(proc.returncode, answer, rows, "answered from the cache" in proc.stderr)


def ordinary(case: Case, call: Call, ignore: bool, cached: bool = False) -> None:
    model, actual, report = case.model, case.outcome, call.answer
    # An ordinary report cannot carry a grade, a receipt or other certificate fields.
    fields = {
        "spec", "model", "version", "seconds", "warnings", "seen_set", "outcome", "unchecked", "trace",
        "generated", "distinct", "depth", "distinct_by_depth", "expected", "expectation_matched", "passed",
    }
    require(call.attempts == [] and call.cached is cached and report.keys() <= fields,
            f"{model}: wrong ordinary cache or proof activity")
    outcome = report["outcome"]
    if actual in ("empty_init", "undefined", "assumption_fault", "view"):
        require(outcome["kind"] == "error" and isinstance(outcome["message"], str), f"{model}: expected error")
        # A view is refused before execution. It has no engine error kind or loaded expectation.
        kind = "undefined" if actual == "assumption_fault" else actual
        cause = {} if actual == "view" else {"cause": kind}
        exact(outcome, dict(kind="error", message=outcome["message"], location=outcome["location"], **cause),
              f"{model}: wrong error cause")
    else:
        wanted = {"ok": dict(kind="ok"), "assumption": dict(kind="assumption", name="no"),
                  "invariant": dict(kind="invariant", name="State::skip_one")}
        exact(outcome, wanted[actual], f"{model}: wrong earlier outcome")

    # Generated includes successors on a completed search, only candidates at an empty frontier.
    if actual == "ok":
        exact(report.get("distinct_by_depth"), [1, 2], f"{model}: expected one admitted start then its toggle")
    elif actual in ("assumption", "assumption_fault", "view"):
        require("distinct_by_depth" not in report, f"{model}: search statistics before initialization")
    else:
        exact(report.get("distinct_by_depth"), [], f"{model}: unexpected initial frontier")
    distinct, depth = (2, 2) if actual == "ok" else (0, 0)
    trace = [dict(action=None, args=[], state=dict(n=1))] if actual == "invariant" else []
    exact([report[k] for k in ("spec", "model", "generated", "distinct", "depth", "unchecked", "trace")],
          [ENTRY, model, case.generated, distinct, depth, list(case.unchecked), trace],
          f"{model}: wrong ordinary evidence")
    matched = actual == "empty_init" and case.expected == "empty_init" and not case.unchecked
    raw = {"ok": 0, "assumption": 10, "invariant": 12}.get(actual, 150)
    expected_exit = 0 if matched else (150 if raw == 150 else 1)
    code = raw if ignore else expected_exit
    exact([call.code, report["expected"], report["expectation_matched"], report["passed"]],
          [code, case.expected, matched, code == 0], f"{model}: wrong expectation or exit")


def valid_digest(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None and value != "0" * 64


def audit(case: Case, result: dict, attempts: list[dict]) -> None:
    """Bind each actual projected success to its final whole proof and exact inherited slot."""
    model = case.model
    request = result["receipt"]["request"]
    require(valid_digest(request), f"{model}: invalid request")
    setting = ["expect", case.position]
    scope = dict(omitted=[setting], constraints=[], pending=[])
    expected = dict(status="verified-projected", semantics="v1.1", engine="finite", scope=scope,
                    receipt=dict(statement=CLAIM, request=request),
                    omissions=[dict(setting=setting, reason={"test-expectation": "empty_init"})])
    exact(result, expected, f"{model}: wrong projected proof or position")
    require([a["route"] for a in attempts] in (["whole"], ["proposed", "whole"]),
            f"{model}: missing or reordered final proof")
    for row in attempts:
        check_costs(row, model)
        require(row["model"] == model and row["request"] == request, f"{model}: stale proof")
        if row["route"] == "proposed" and row["status"] == "unverified":
            require(row["statement"] == "-" and "omitted" not in row, f"{model}: false prior verdict")
            continue
        errors = audit_errors(row, CLAIM, "verified-projected")
        require(not errors, f"{model}: invalid proof audit {errors}")
        exact(row.get("omitted"), [setting], f"{model}: wrong audited slot")


def baseline(case: Case, call: Call) -> None:
    """The raw response and raw proof attempts are independent of grading."""
    model = case.model
    result = call.answer["result"]
    exact(call.answer, dict(model=model, experimental=True, unsigned=True, profile=PROFILE, result=result),
          f"{model}: unexpected grade or envelope")
    require(not call.cached, f"{model}: ordinary cache used for source proof")
    if case.outcome == "ok":
        exact(call.code, 0, f"{model}: projected success missing")
        audit(case, result, call.attempts)
        return

    # Rust reports an excluded start's invariant before the later init fault.
    # The loader runs the complete initializer first, so it cannot prove a state outcome here.
    dispatched = case.outcome not in ("empty_init", "view")
    scope = None
    if dispatched:
        constraints = [] if case.constraint is None else [["constraints", case.constraint]]
        scope = dict(omitted=[["expect", case.position]], constraints=constraints, pending=[])
    require(isinstance(result.get("reason"), str) and result["reason"], f"{model}: missing refusal")
    exact([call.code, result], [15, dict(status="unverified", scope=scope, reason=result["reason"])],
          f"{model}: refusal changed or acquired a state verdict")
    require(bool(call.attempts) == dispatched, f"{model}: wrong dispatch boundary")
    for row in call.attempts:
        check_costs(row, model)
        require(row["model"] == model and row["statement"] == "-" and row["status"] == "unverified"
                and "omitted" not in row and row["request"] == call.attempts[0]["request"]
                and valid_digest(row["request"]) and isinstance(row.get("route"), str) and row["route"],
                f"{model}: stale or settled refusal")


def initializer_audit(case: Case, attempts: list[dict]) -> str:
    model = case.model
    require(len(attempts) == 1, f"{model}: missing or repeated initializer audit")
    row = attempts[0]
    check_costs({k: v for k, v in row.items() if k not in ("constraints", "pending")}, model)
    errors = audit_errors(row, "EmptyInitStatementV11.Claim", "graded")
    require(not errors and row["model"] == model and row["route"] == "empty-init"
            and valid_digest(row["request"]), f"{model}: wrong initializer audit {errors}")
    exact([row["replay"]["processes"], row["audit"]["processes"], row["proposal"]["processes"]],
          [1, 1, 0], f"{model}: expected a single proof and audit without a search")
    constraints = [] if case.constraint is None else [["constraints", case.constraint]]
    exact([row["omitted"], row["constraints"], row["pending"]],
          [[["expect", case.position]], constraints, []], f"{model}: wrong initializer scope")
    return row["request"]


def check_pair(case: Case, raw: Call, graded: Call) -> str | None:
    baseline(case, raw)
    model, actual = case.model, case.comparison()
    empty = actual == "empty_init"
    if empty:
        request = initializer_audit(case, graded.attempts)
    else:
        stripped = {k: v for k, v in graded.answer.items() if k != "test_grade"}
        baseline(case, Call(graded.code, stripped, graded.attempts, graded.cached))
        require(semantics(raw.attempts) == semantics(graded.attempts), f"{model}: audit drift")
        request = raw.attempts[0]["request"] if raw.attempts else None
    expected = dict(raw.answer)
    if actual is not None:
        expected["test_grade"] = dict(
            statement="GradeStatementV11.Claim", request=request, slot=None,
            grade=dict(position=case.position, expected=dict(kind="empty_init", name=None),
                       actual=dict(kind=actual, name=None), matched=empty, setting=None, occurrence=None))
    exact([graded.code, graded.cached, graded.answer], [raw.code, False, expected],
          f"{model}: grade or raw response drift")
    return request


def fixtures() -> None:
    # The parser sees only the authored entries. The audited successes above check the
    # effective position on each corresponding nonempty model, without a second resolver.
    expected = {"base": (None, ("init", "next", "expect"))}
    expected.update({c.model: (c.parent, c.keys) for c in CASES})
    for dump in DUMPS:
        proc = subprocess.run([dump, ENTRY], text=True, capture_output=True, check=True)
        graph = json.loads(proc.stdout, object_pairs_hook=unique, parse_constant=invalid_number)
        exact([graph["entry"], [f["path"] for f in graph["files"]]], [ENTRY, [ENTRY]], "unexpected input graph")
        exact(graph["lowered"], dict.fromkeys(expected), "fixture failed to lower")
        models = [item["Model"] for item in graph["files"][0]["ast"]["items"] if "Model" in item]
        exact(sorted(m["name"]["text"] for m in models), sorted(expected), "missing or duplicate model")
        for model in models:
            name, parent = model["name"]["text"], model["base"]
            entries = model["entries"]
            require(all(e.keys() == {"Set"} for e in entries), f"{name}: unexpected model entry")
            keys = tuple(e["Set"]["key"]["text"] for e in entries)
            require((parent and parent["text"], keys) == expected[name], f"{name}: changed inheritance or entry order")


def collect(case: Case, home: Path) -> dict[str, Call]:
    calls = {}
    cache = home / "unused"
    for ignore in (False, True):
        flags = ["--json", "--no-cache"] + (["--ignore-expect"] if ignore else [])
        calls["ignored" if ignore else "ordinary"] = invoke(case, flags, cache)

    for label, flags in (("raw", FLAGS), ("graded", [*FLAGS, GRADE])):
        calls[label] = invoke(case, flags, cache)

    if case.model == "empty":
        calls["no_consent"] = invoke(case, ["--experimental-source-certificate", GRADE], cache)
        calls["exhausted"] = invoke(case, [*FLAGS, GRADE], cache, exhaust=True)

    if case.model in CACHE_CASES:
        for first in (False, True):
            order = "ignore-first" if first else "expect-first"
            cache = home / f"{case.model}-{order}"
            for warm, ignore in ((False, first), (True, not first)):
                flags = ["--json", "--workers", "4" if warm else "1"] + (["--ignore-expect"] if ignore else [])
                label = ("warm_" if warm else "cold_") + ("ignored" if ignore else "expected")
                calls[label] = invoke(case, flags, cache)
        calls["graded_first"] = invoke(case, [*FLAGS, GRADE], cache)
        calls["raw_second"] = invoke(case, FLAGS, cache)
    check_calls(case, calls)
    return calls


def check_calls(case: Case, calls: dict[str, Call]) -> str | None:
    """Use the same checks for live and saved calls, including both cache and certificate orders."""
    model = case.model
    labels = {"ordinary", "ignored", "raw", "graded"}
    if model in CACHE_CASES:
        labels.update({"cold_expected", "warm_ignored", "cold_ignored", "warm_expected",
                       "graded_first", "raw_second"})
    if model == "empty":
        labels.update({"no_consent", "exhausted"})
    require(calls.keys() == labels, f"{model}: missing or unexpected calls")
    for label, call in calls.items():
        require(type(call.code) is int and type(call.cached) is bool and isinstance(call.attempts, list)
                and isinstance(call.answer, dict), f"{model}: malformed call")
        if label in ("no_consent", "exhausted"):
            exact(asdict(call), asdict(calls["raw"]), f"{model}: {label} did not preserve the raw refusal")
        elif label not in ("raw", "graded", "graded_first", "raw_second"):
            ordinary(case, call, label.endswith("ignored"), label.startswith("warm_"))
            report = call.answer
            seconds = report["seconds"]
            require(type(report["version"]) is int and report["version"] == 1
                    and type(seconds) in (int, float) and math.isfinite(seconds) and seconds >= 0,
                    f"{model}: invalid report version or duration")
    raw = calls["raw"]
    request = check_pair(case, raw, calls["graded"])
    if model in CACHE_CASES:
        reverse = check_pair(case, calls["raw_second"], calls["graded_first"])
        require(request == reverse, f"{model}: order changed the request")
        exact(calls["raw_second"].answer, raw.answer, f"{model}: order changed the result")
    return request


def validate_packet(text: str, revision: str, tools: dict[str, str] | None = None, *,
                    checksum: str | None = None) -> dict:
    """Validate against checkout sources and external tool pins or a retained stdout hash. Never invoke tools."""
    try:
        require(tools is not None or checksum is not None, "missing independent evidence pin")
        if checksum is not None:
            require(sha256(text.encode()).hexdigest() == checksum, "changed baseline bytes")
        packet = json.loads(text, object_pairs_hook=unique, parse_constant=invalid_number)
        require(packet.keys() == {"diagnostic", "revision", "run", "tools", "entry", "sha256",
                                  "flags", "grade_flag", "cases"}
                and packet["diagnostic"] == "empty-init-grade", "wrong grade diagnostic")
        require(re.fullmatch("[0-9a-f]{40}", revision) and packet["revision"] == revision
                and re.fullmatch("[0-9a-f]{32}", packet["run"]), "wrong revision or run")
        pins = packet["tools"]
        require(pins.keys() == {BIN, *DUMPS, "lean"} and all(valid_digest(h) for h in pins.values())
                and (tools is None or pins == tools), "wrong tool digests")
        require(packet["entry"] == ENTRY and packet["sha256"] == digest(ROOT / ENTRY), "wrong fixture")
        exact([packet["flags"], packet["grade_flag"]], [FLAGS, GRADE], "wrong command flags")
        cases = packet["cases"]
        require(cases.keys() == {case.model for case in CASES}, "missing or unexpected controls")
        requests = set()
        for case in CASES:
            calls = {}
            for label, fields in cases[case.model].items():
                # Do not let the live Call default silently replace a missing cache observation.
                require(fields.keys() == {"code", "answer", "attempts", "cached"}, f"{case.model}: wrong call fields")
                calls[label] = Call(**fields)
            request = check_calls(case, calls)
            if request is not None:
                require(request not in requests, f"{case.model}: reused request")
                requests.add(request)
    except (KeyError, TypeError, IndexError, AttributeError, OSError, OverflowError) as error:
        raise ValueError("malformed empty-init evidence") from error
    return packet


def main(revision: str) -> None:
    require(Path.cwd() == ROOT and re.fullmatch("[0-9a-f]{40}", revision), "run at repo root with full revision")
    tools = tool_digests()
    source = digest(ENTRY)
    fixtures()
    cases = {}
    with tempfile.TemporaryDirectory() as tmp:
        for case in CASES:
            calls = collect(case, Path(tmp))
            cases[case.model] = {key: asdict(call) for key, call in calls.items()}
            print(case.model, "ordinary", calls["ordinary"].code, "ignored", calls["ignored"].code,
                  "f0", calls["raw"].code, "comparison", case.comparison(), file=sys.stderr)
    require(tools == tool_digests() and source == digest(ENTRY), "changed tools or source")
    packet = dict(diagnostic="empty-init-grade", revision=revision, run=uuid.uuid4().hex,
                  tools=tools, entry=ENTRY, sha256=source, flags=FLAGS, grade_flag=GRADE, cases=cases)
    text = json.dumps(packet, separators=(",", ":"), allow_nan=False)
    validate_packet(text, revision, tools)
    print(text)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--validate"]:
        try:
            revision, path, checksum = sys.argv[2:]
            packet = validate_packet(Path(path).read_bytes().decode(), revision, checksum=checksum)
        except (OSError, ValueError) as error:
            sys.exit(f"invalid empty-init packet: {error}")
        print("validated", packet["run"], len(packet["cases"]), "empty-init controls")
    else:
        main(*sys.argv[1:])

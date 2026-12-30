"""Experimental model-view refusals and unreduced controls. No view coverage credit."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cases import BIN, DUMPS, FLAGS
from expansion import SOURCES
from grade_evidence import ORDINARY, exact
from inventory import require
from probe_attempts import check_attempts
from run import digest
from validate import CORPUS

ENTRY = "ci/language_pairs/last/duties.spock"
TOGGLE, JUMP = "viewed_ok", "viewed_bad"
MODELS = (TOGGLE, JUMP)
REFUSAL = "spock check doesn't check views on the full state graph"
MODES = (("ordinary", ORDINARY), ("experimental", FLAGS))


@dataclass(frozen=True)
class Variant:
    colliding: bool
    viewed: bool

    def source(self) -> bytes:
        original = Path(ENTRY).read_bytes()
        require(sha256(original).hexdigest() == SOURCES[ENTRY], "changed duties fixture")
        source = original
        if self.colliding:
            # Keeping only the first state with key 0 would discard the sole
            # predecessor of 2. Keep the child's inherited invariant and view.
            source = source.replace(b"self.n + 1", b"self.n / 2")
            source = source.replace(b"2 - self.n", b"(self.n + 1) % 3")
        if not self.viewed:
            source = source.replace(b"view = State::key; ", b"")
        return source

    def violation(self, model: str) -> tuple[int, ...]:
        if model == TOGGLE:
            return ()
        require(model == JUMP, "unknown model")
        return (0, 1, 2) if self.colliding else (0, 2)


def parser_fields(node: object) -> None:
    # surface_ast_dump adds a legacy name for the typed closure in State::safe.
    # The installed source_certificate::graph serializes the raw pattern alone.
    if isinstance(node, list):
        for item in node:
            parser_fields(item)
    elif isinstance(node, dict):
        if "Closure" in node:
            for param in node["Closure"]["params"]:
                exact([param.pop("name")], param["pattern"]["kind"]["Path"]["segments"],
                      "inconsistent closure name")
        for item in node.values():
            parser_fields(item)


def parser_graph(dump: dict) -> dict:
    require(dump.get("entry") == ENTRY and [f["path"] for f in dump["files"]] == [ENTRY],
            "wrong source graph")
    for model in MODELS:
        require(model in dump["models"] and dump["lowered"][model] is None, f"{model} did not lower")
        duty = dict(model=model, invariant=["State::small"], step_property=[], temporal=[],
                    refinement=[], fairness=0)
        exact([row for row in dump["inventory"] if row["model"] == model], [duty], "wrong invariant inventory")
    dump.pop("inventory")
    dump["lowered"] = {}
    parser_fields(dump["files"])
    return dump


def request_digest(graph: dict, model: str, trace: tuple[int, ...]) -> str:
    """Reconstruct the expected request for comparison only. Never send it to the checker."""
    if trace:
        engine = dict(trace=[dict(state=dict(n=n)) for n in trace])
    else:
        nodes = [{"Struct": [0, [{"Int": n}]]} for n in (0, 1)]
        engine = dict(certificate=dict(constrained=False, nodes=nodes))
    request = dict(graph=graph, model=model, consent=True, limit=10_000, hint=None, engine=engine)
    raw = json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(raw.encode()).hexdigest()


def ordinary(variant: Variant, model: str, call: dict) -> None:
    trace = variant.violation(model)
    passed = not variant.viewed and not trace
    seconds = call["report"].get("seconds")
    require(type(seconds) in (int, float) and seconds >= 0, "invalid elapsed time")
    expected = dict(version=1, spec=ENTRY, model=model, seconds=seconds, unchecked=[], trace=[],
                    passed=passed, expectation_matched=passed, expected=None if variant.viewed else "ok")
    diagnostic = None
    if variant.viewed:
        expected.update(outcome=dict(kind="error", message=REFUSAL, location=None),
                        distinct=0, generated=0, depth=0)
        diagnostic = dict(version=1, kind="diagnostic", spec=ENTRY, model=model, message=REFUSAL,
                          detail=f"{model}: {REFUSAL}\n")
    else:
        expected.update(warnings=[], seen_set="plain")
        if trace:
            steps = [dict(action="State::jump" if i else None, args=[], state=dict(n=n))
                     for i, n in enumerate(trace)]
            expected.update(outcome=dict(kind="invariant", name="State::small"), trace=steps,
                            distinct=len(trace), generated=len(trace), depth=len(trace),
                            distinct_by_depth=list(range(1, len(trace))))
        else:
            expected.update(outcome=dict(kind="ok"), distinct=2, generated=3, depth=2, distinct_by_depth=[1, 2])
    exact([call["exit"], call["report"], call["diagnostic"], call["attempts"]],
          [150 if variant.viewed else int(bool(trace)), expected, diagnostic, []], "wrong ordinary evidence")


def experimental(variant: Variant, model: str, call: dict, request: str | None) -> None:
    report, attempts = call["report"], call["attempts"]
    result = report["result"]
    exact(report, dict(model=model, profile=CORPUS["PROFILE"], experimental=True, unsigned=True, result=result),
          "wrong experimental envelope")
    if variant.viewed:
        refusal = dict(status="unverified", reason="engine refused: " + REFUSAL, scope=None)
        exact([call["exit"], result], [15, refusal], "wrong view refusal")
        exact(attempts, [], "unexpected attempt on viewed model")
    else:
        require(request is not None, "missing control request")
        receipt = dict(statement="SourceStatementV11.Claim", request=request)
        expected = dict(status="verified-full", engine="finite", semantics="v1.1", receipt=receipt)
        trace = variant.violation(model)
        route = "whole"
        if trace:
            expected.update(status="refuted", states=len(trace), failure=dict(predicateFalse=dict(slot=0)),
                            scope=dict(omitted=[], constraints=[], pending=[]))
            route = "spans"
        elif result.get("engine") == "induction":
            # The toggle has no declared induction argument.
            expected["engine"] = "induction"
            receipt["invariants"] = "proposed"
            route = "proposed"
        exact([call["exit"], result], [int(bool(trace)), expected], "wrong control verdict or request")
        check_attempts(attempts, model, result)
        final = attempts[-1]
        require(final["route"] == route and final["reason"] == "-"
                and all("omitted" not in a and "receipt" not in a and "test_grade" not in a for a in attempts),
                "wrong control audit")
        if len(attempts) > 1:
            require(len(attempts) == 2 and route == "whole" and attempts[0]["route"] == "proposed"
                    and attempts[0]["statement"] == "-", "unexpected retry")
    CORPUS["shaped"](result)


def validate(variant: Variant, model: str, request: str | None, calls: dict) -> None:
    checksum = sha256(variant.source()).hexdigest()
    require(calls.keys() == {"ordinary", "experimental"}, "missing call")
    for mode, flags in MODES:
        call = calls[mode]
        fields = {"source", "command", "report", "exit", "attempts"}
        if mode == "ordinary":
            fields.add("diagnostic")
        require(call.keys() == fields and call["source"] == checksum, "wrong source or fields")
        exact(call["command"], [BIN, "check", ENTRY, "--model", model, *flags], "wrong command")
    ordinary(variant, model, calls["ordinary"])
    experimental(variant, model, calls["experimental"], request)


def invoke(root: Path, checksum: str, command: list[str], log: Path) -> dict:
    log.touch(exist_ok=False)
    require(digest(root / ENTRY) == checksum, "changed input before call")
    proc = subprocess.run([Path(command[0]).resolve(), *command[1:]], cwd=root, capture_output=True,
                          env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log.resolve())))
    raw = log.read_bytes()
    # Retain the command, replies and isolated log before interpreting any verdict.
    print("SPOCK_SOURCE_COSTS=" + log.name, *command, "exit", proc.returncode, "cost bytes", len(raw), flush=True)
    if command[0] == BIN or proc.returncode or proc.stderr or raw:
        print(proc.stdout.decode(), proc.stderr.decode(), raw.decode(), sep="", flush=True)
    require(digest(root / ENTRY) == checksum, "changed input during call")
    report = CORPUS["decode_record"](proc.stdout)
    if command[0] != BIN:
        require(proc.returncode == 0 and not proc.stderr and not raw and "error" not in report, report)
        print("lowered", report["lowered"], flush=True)
        return parser_graph(report)
    call = dict(command=command, source=checksum, exit=proc.returncode, report=report,
                attempts=[CORPUS["decode_record"](line) for line in raw.splitlines()])
    if "--json" in command:
        call["diagnostic"] = CORPUS["decode_record"](proc.stderr) if proc.stderr else None
    elif proc.returncode == 15:
        require(not proc.stderr, "unexpected refusal diagnostic")
    return call


def collect() -> dict[tuple[Variant, str], tuple[str | None, dict]]:
    tools = {tool: digest(tool) for tool in (BIN, *DUMPS)}
    print("sha256", tools, flush=True)
    samples = {}
    requests = set()
    for viewed in (True, False):
        for colliding in (False, True):
            variant = Variant(colliding, viewed)
            source = variant.source()
            checksum = sha256(source).hexdigest()
            print(variant, ENTRY, checksum, flush=True)
            print(source.decode(), end="", flush=True)
            with TemporaryDirectory() as tmp:
                logs = Path(tmp)
                root = Path.cwd() if viewed and not colliding else logs
                if root == logs:
                    (root / ENTRY).parent.mkdir(parents=True)
                    (root / ENTRY).write_bytes(source)
                release, gate = [invoke(root, checksum, [tool, "--inventory", ENTRY], logs / f"dump-{i}.jsonl")
                                 for i, tool in enumerate(DUMPS)]
                exact(release, gate, "dump profiles disagree")
                for model in MODELS:
                    cmd = [BIN, "check", ENTRY, "--model", model]
                    calls = {mode: invoke(root, checksum, cmd + flags, logs / f"{model}-{mode}.jsonl")
                             for mode, flags in MODES}
                    request = None if viewed else request_digest(gate, model, variant.violation(model))
                    validate(variant, model, request, calls)
                    if request is not None:
                        require(request not in requests, "reused control request")
                        requests.add(request)
                    samples[variant, model] = request, calls
                    print(variant, model, calls["ordinary"]["exit"], calls["experimental"]["exit"],
                          calls["experimental"]["report"]["result"]["status"], request or "-", flush=True)
    require(tools == {tool: digest(tool) for tool in tools}, "changed CLI or parser")
    print("View refusals and unreduced controls passed. Zero setting.view credit.", flush=True)
    return samples


if __name__ == "__main__":
    collect()

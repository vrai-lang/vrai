"""Experimental diagnostics for F0019 conditionals, outside the language matrix."""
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
from typing import Literal

from cases import BIN, DUMPS, FLAGS
from grade_evidence import ORDINARY, exact
from inventory import require
from probe_attempts import check_attempts
from run import digest
from validate import CORPUS

FIXTURE = Path("ci/language_pairs/first/no_else.spock")
SOURCE_SHA = "6c230b0cd0f8c37c5a86c2cac3d1dfc0a955930e545a98a70c169bc5ede71ebb"
DUMP = DUMPS[1]
VALUE = "an `if` that has a value needs an `else`"
ACTION = "an action's `if` needs an `else`; for a guard, write `require`"
MODELS = ("no_else_ok", "no_else_bad")
Form = Literal["value", "action", "else", "require", "disabled"]


@dataclass(frozen=True)
class Case:
    form: Form
    model: str

    @property
    def entry(self) -> str:
        return str(FIXTURE) if self.form == "value" else FIXTURE.name

    @property
    def refusal(self) -> str | None:
        return {"value": VALUE, "action": ACTION}.get(self.form)

    @property
    def jump(self) -> bool:
        return self.model == "no_else_bad"

    def source(self) -> tuple[bytes, int, int]:
        """Change only the selected action after making the Boolean total."""
        raw = FIXTURE.read_bytes()
        require(sha256(raw).hexdigest() == SOURCE_SHA, "changed no_else fixture")
        focus = b"if self.n < 2 { true }"
        if self.form != "value":
            raw = raw.replace(focus, focus + b" else { false }")
            body = b"State { n: 2 - self.n }" if self.jump else b"State { n: 1 - self.n }"
            if self.form in ("action", "else"):
                focus = b"if self.n >= 0 { " + body + b" }"
                if self.form == "else":
                    focus += b" else { self }"
                raw = raw.replace(body, focus)
            else:
                focus = b"require self.n > 0;" if self.form == "disabled" else b"require self.n >= 0;"
                raw = raw.replace(body, focus + b" " + body)
        require(raw.count(focus) == 1, "ambiguous conditional")
        start = raw.index(focus)
        return raw, start, start + len(focus)


def request_digest(root: Path, case: Case) -> str:
    """Reconstruct the default CLI request for comparison only, using its own parser."""
    raw = subprocess.check_output([Path(DUMP).resolve(), "--inventory", case.entry], cwd=root)
    graph = CORPUS["decode_record"](raw)
    require(graph.get("entry") == case.entry and [f["path"] for f in graph["files"]] == [case.entry]
            and sorted(graph["models"]) == sorted(MODELS)
            and graph["lowered"] == dict.fromkeys(MODELS), "wrong source graph")
    inventory = graph.pop("inventory")
    exact([row for row in inventory if row["model"] == case.model],
          [dict(model=case.model, invariant=["State::safe"], step_property=[], temporal=[],
                refinement=[], fairness=0)], "wrong invariant inventory")
    # source_certificate::selected sends the raw graph and the engine's closure
    # or named trace. Neither the inventory nor any lowering verdict is sent.
    graph["lowered"] = {}
    if case.form == "disabled" or case.jump:
        states = [0] if case.form == "disabled" else [0, 2]
        engine = dict(trace=[dict(state=dict(n=n)) for n in states])
    else:
        nodes = [{"Struct": [0, [{"Int": n}]]} for n in (0, 1)]
        engine = dict(certificate=dict(constrained=False, nodes=nodes))
    request = dict(graph=graph, model=case.model, consent=True, limit=10_000, hint=None, engine=engine)
    encoded = json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(encoded.encode()).hexdigest()


def observe(case: Case) -> tuple[str | None, dict]:
    source, start, end = case.source()
    checksum = sha256(source).hexdigest()
    # Keep the reproducer, byte span and raw replies in stdout even on a mismatch.
    print(case.form, case.model, case.entry, checksum, f"bytes {start}..{end}", flush=True)
    print(source.decode(), end="", flush=True)
    with TemporaryDirectory() as tmp:
        root = Path.cwd() if case.form == "value" else Path(tmp)
        path = root / case.entry
        if case.form != "value":
            path.write_bytes(source)
        calls = {}
        for mode, flags in (("ordinary", ORDINARY), ("experimental", FLAGS)):
            log = Path(tmp) / f"{mode}.jsonl"
            log.touch(exist_ok=False)
            command = [BIN, "check", case.entry, "--model", case.model, *flags]
            require(digest(path) == checksum, "changed input before check")
            proc = subprocess.run([Path(BIN).resolve(), *command[1:]], cwd=root,
                                  env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log.resolve())),
                                  capture_output=True, text=True)
            attempts = log.read_text()
            print(*command, "exit", proc.returncode, flush=True)
            print(proc.stdout, proc.stderr, attempts, sep="", flush=True)
            require(digest(path) == checksum, "changed input during check")
            calls[mode] = dict(command=command, source=checksum, exit=proc.returncode,
                               report=CORPUS["decode_record"](proc.stdout),
                               attempts=[CORPUS["decode_record"](line) for line in attempts.splitlines()])
            if mode == "ordinary":
                calls[mode]["diagnostic"] = CORPUS["decode_record"](proc.stderr) if proc.stderr else None
        request = None if case.refusal else request_digest(root, case)
        require(digest(path) == checksum, "changed input during inventory")
        if request is not None:
            print("expected request", case.form, case.model, request, flush=True)
        return request, calls


def ordinary(case: Case, call: dict, source: bytes, start: int) -> None:
    report = call["report"]
    seconds = report.get("seconds")
    require(type(seconds) in (float, int) and seconds >= 0, "invalid elapsed time")
    passed = not (case.refusal or case.jump or case.form == "disabled")
    expected = dict(version=1, model=case.model, spec=case.entry, seconds=seconds, unchecked=[],
                    expected=None if case.refusal else "ok", passed=passed, expectation_matched=passed)
    diagnostic = call["diagnostic"]
    if case.refusal:
        location = dict(file=case.entry, line=source.count(b"\n", 0, start) + 1,
                        column=start - source.rfind(b"\n", 0, start))
        outcome = dict(kind="error", message=case.refusal, location=location)
        expected.update(outcome=outcome, trace=[], distinct=0, generated=0, depth=0)
        require(isinstance(diagnostic, dict) and case.refusal in diagnostic.get("detail", ""),
                "missing lowering diagnostic")
        exact(diagnostic, dict(version=1, spec=case.entry, model=case.model, kind="diagnostic",
                               message=case.refusal, detail=diagnostic["detail"]), "wrong lowering diagnostic")
    else:
        require(diagnostic is None, "unexpected ordinary diagnostic")
        initial = dict(action=None, args=[], state=dict(n=0))
        expected.update(warnings=[], seen_set="plain", distinct_by_depth=[1])
        if case.form == "disabled":
            # Deadlock checking defaults to true. Only init generated a state.
            expected.update(outcome=dict(kind="deadlock"), trace=[initial], distinct=1, generated=1, depth=1)
        elif case.jump:
            jump = dict(action="State::jump", args=[], state=dict(n=2))
            expected.update(outcome=dict(kind="invariant", name="State::safe"), trace=[initial, jump],
                            distinct=2, generated=2, depth=2)
        else:
            expected.update(outcome=dict(kind="ok"), trace=[], distinct=2, generated=3, depth=2,
                            distinct_by_depth=[1, 2])
    exact([call["exit"], report, call["attempts"]], [150 if case.refusal else int(not passed), expected, []],
          "wrong ordinary evidence")


def experimental(case: Case, call: dict, request: str | None) -> None:
    report, attempts = call["report"], call["attempts"]
    result = report["result"]
    exact(report, dict(model=case.model, experimental=True, unsigned=True, profile=CORPUS["PROFILE"],
                       result=result), "wrong experimental envelope")
    if case.refusal:
        refusal = dict(status="unverified", reason="engine refused: " + case.refusal, scope=None)
        exact([call["exit"], result, attempts], [15, refusal, []], "wrong experimental refusal")
    else:
        require(request is not None, "missing source request")
        receipt = dict(statement="SourceStatementV11.Claim", request=request)
        expected = dict(status="verified-full", engine="finite", semantics="v1.1", receipt=receipt)
        disabled = case.form == "disabled"
        failed = disabled or case.jump
        route = "whole"
        if failed:
            expected.update(status="refuted", states=1 if disabled else 2,
                            failure="deadlock" if disabled else dict(predicateFalse=dict(slot=0)),
                            scope=dict(omitted=[], constraints=[], pending=[]))
            if not disabled:
                route = "spans"
        elif result.get("engine") == "induction":
            # The toggle has no declared induction argument.
            expected["engine"] = "induction"
            receipt["invariants"] = "proposed"
            route = "proposed"
        exact([call["exit"], result], [int(failed), expected], "wrong checked result")
        check_attempts(attempts, case.model, result)
        require(attempts[-1].get("route") == route and attempts[-1].get("reason") == "-"
                and all("omitted" not in a and "receipt" not in a for a in attempts)
                and all(a.get("statement") == "-" for a in attempts[:-1]), "wrong audit route")
    CORPUS["shaped"](result)


def validate(case: Case, request: str | None, calls: dict) -> None:
    source, start, _ = case.source()
    require(calls.keys() == {"ordinary", "experimental"}, "wrong calls")
    for mode, flags in (("ordinary", ORDINARY), ("experimental", FLAGS)):
        call = calls[mode]
        fields = {"command", "source", "exit", "report", "attempts"}
        if mode == "ordinary":
            fields.add("diagnostic")
        require(call.keys() == fields and call["source"] == sha256(source).hexdigest(), "wrong source")
        exact(call["command"], [BIN, "check", case.entry, "--model", case.model, *flags], "wrong command")
    ordinary(case, calls["ordinary"], source, start)
    experimental(case, calls["experimental"], request)


def collect() -> dict[Case, tuple[str | None, dict]]:
    tools = {tool: digest(tool) for tool in (BIN, DUMP)}
    print("sha256", tools, flush=True)
    samples = {}
    for form in ("value", "action", "else", "require", "disabled"):
        for model in MODELS:
            case = Case(form, model)
            samples[case] = observe(case)
    require(tools == {tool: digest(tool) for tool in tools}, "changed CLI or parser")
    seen = set()
    for case, (request, calls) in samples.items():
        validate(case, request, calls)
        if request is not None:
            require(request not in seen, "reused request")
            seen.add(request)
        print(case.form, case.model, calls["ordinary"]["exit"], calls["experimental"]["exit"],
              calls["experimental"]["report"]["result"]["status"], request or "-", flush=True)
    return samples


if __name__ == "__main__":
    collect()
